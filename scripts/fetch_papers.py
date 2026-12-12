"""List the frozen batch or retrieve its original PDFs with qatlas-cli."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ARXIV = r"(?:[0-9]{4}\.[0-9]{4,5}|[A-Za-z][A-Za-z0-9.-]*/[0-9]{7})"
XMP_METADATA_DATE = re.compile(
    rb'xmp:MetadataDate="[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\.[0-9]{6}\+00:00"'
)
PDF_TRAILER_ID = re.compile(rb'/ID \[<[0-9a-f]{32}><[0-9a-f]{32}>\]')


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def roster():
    batch = load(ROOT / "workflow/batch.json")
    papers = batch["papers"]
    if not isinstance(papers, list) or not papers:
        raise ValueError("empty or invalid batch paper list")
    metadata = ROOT / "metadata"
    index = metadata / "papers.json"
    published = set(load(index)) if index.exists() else set()
    details = {p.stem for p in (metadata / "papers").glob("*.json")}
    if published != details:
        raise ValueError(f"Paper index differs from its records: {sorted(published ^ details)}")
    ids, works, atlas_ids = set(), set(), set()
    for paper in papers:
        pid, work, qa = paper["paper_id"], paper["arxiv_id"], paper["qatlas_id"]
        source = paper["source"]
        edition = source["versioned_arxiv_id"]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", pid) or not re.fullmatch(ARXIV, work):
            raise ValueError(f"invalid Paper or arXiv ID: {pid}, {work}")
        if not re.fullmatch(r"qa_[a-z0-9]+", qa) or not paper["title"].strip():
            raise ValueError(f"{pid}: missing QAtlas identity or title")
        if not re.fullmatch(re.escape(work) + r"v[1-9][0-9]*", edition):
            raise ValueError(f"{pid}: expected the exact arXiv edition of {work}")
        if source["url"] != f"https://arxiv.org/pdf/{edition}" or not re.fullmatch(r"[0-9a-f]{64}", source["sha256"]):
            raise ValueError(f"{pid}: invalid fixed PDF URL or SHA-256")
        if "canonical_pdf_sha256" in source or "canonical_pdf_bytes" in source:
            csha = source.get("canonical_pdf_sha256")
            cbytes = source.get("canonical_pdf_bytes")
            if not isinstance(csha, str) or not re.fullmatch(r"[0-9a-f]{64}", csha) or not isinstance(cbytes, int) or cbytes <= 0:
                raise ValueError(f"{pid}: invalid canonical PDF digest or byte length")
        if pid in ids or work in works or qa in atlas_ids:
            raise ValueError(f"{pid}: duplicate paper identity")
        ids.add(pid)
        works.add(work)
        atlas_ids.add(qa)
        if pid not in published:
            continue  # Selected papers can be downloaded before formalization.
        detail = load(metadata / "papers" / f"{pid}.json")
        original = detail["source"]
        if (detail["id"], detail["title"], detail["arxiv_id"], work + original["version"],
            original["url"], original["sha256"]) != (pid, paper["title"], work, edition,
                                                     source["url"], source["sha256"]):
            raise ValueError(f"{pid}: batch and Metadata disagree on identity or fixed source")
    if published - ids:
        raise ValueError(f"published papers missing from the batch: {sorted(published - ids)}")
    return papers


def canonical_pdf_digest(data):
    masked, xmp_count = XMP_METADATA_DATE.subn(
        rb'xmp:MetadataDate="0000-00-00T00:00:00.000000+00:00"', data
    )
    masked, id_count = PDF_TRAILER_ID.subn(
        rb'/ID [<00000000000000000000000000000000><00000000000000000000000000000000>]', masked
    )
    if xmp_count != 1 or id_count != 1:
        return None
    return hashlib.sha256(masked).hexdigest()


def match_pdf(path, source):
    if not path.is_file():
        return None, None
    data = path.read_bytes()
    if not data.startswith(b"%PDF-"):
        return None, None
    raw = hashlib.sha256(data).hexdigest()
    if raw == source["sha256"]:
        return "exact", raw
    csha = source.get("canonical_pdf_sha256")
    cbytes = source.get("canonical_pdf_bytes")
    if csha and cbytes and len(data) == cbytes and canonical_pdf_digest(data) == csha:
        return "canonical_restamp", raw
    return None, raw


def fetch(paper, directory):
    source = paper["source"]
    edition, expected = source["versioned_arxiv_id"], source["sha256"]
    filename = edition.replace("/", "__") + ".pdf"
    target = directory / filename
    mode, actual = match_pdf(target, source)
    if mode == "exact":
        print(f"verified existing {edition} {expected}")
        return
    if mode == "canonical_restamp":
        print(
            f"verified existing {edition} raw={actual} canonical={source['canonical_pdf_sha256']} "
            f"(arXiv pikepdf XMP/ID restamp of frozen {expected})"
        )
        return
    with TemporaryDirectory(dir=directory) as tmp:
        subprocess.run(["qatlas", "parser", edition, "-o", tmp], check=True)
        pdf = Path(tmp) / filename
        mode, actual = match_pdf(pdf, source)
        if mode is None:
            raise ValueError(f"{edition}: downloaded PDF differs from the frozen SHA-256 {expected} (got {actual})")
        pdf.replace(target)
    if mode == "exact":
        print(f"verified {edition} {expected}")
    else:
        print(
            f"verified {edition} raw={actual} canonical={source['canonical_pdf_sha256']} "
            f"(arXiv pikepdf XMP/ID restamp of frozen {expected})"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true", help="check and list paper identities, editions and digests")
    mode.add_argument("--check-registry", action="store_true", help="verify QAtlas IDs using your configured server login")
    mode.add_argument("--download", type=Path, metavar="DIR", help="write checksum-verified PDFs to DIR")
    args = parser.parse_args()
    try:
        papers = roster()
        if args.list:
            print("Paper ID\tQAtlas ID\tarXiv edition\tSHA-256\tTitle")
            for paper in papers:
                source = paper["source"]
                print(paper["paper_id"], paper["qatlas_id"], source["versioned_arxiv_id"],
                      source["sha256"], paper["title"], sep="\t")
        elif args.check_registry:
            for paper in papers:
                raw = subprocess.check_output(["qatlas", "paper", "get", "metadata", paper["qatlas_id"]])
                entry = json.loads(raw)
                if (entry["paper_id"], entry["arxiv_id"]) != (paper["qatlas_id"], paper["arxiv_id"]):
                    raise ValueError(f"{paper['paper_id']}: QAtlas registry identity mismatch")
                print(f"{paper['paper_id']} {entry['paper_id']} {entry['arxiv_id']}")
        else:
            args.download.mkdir(parents=True, exist_ok=True)
            for paper in papers:
                fetch(paper, args.download)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Paper retrieval failed: {error}\n")


if __name__ == "__main__":
    main()
