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


def matches(path, expected):
    if not path.is_file():
        return False
    with path.open("rb") as stream:
        if stream.read(5) != b"%PDF-":
            return False
        stream.seek(0)
        return hashlib.file_digest(stream, "sha256").hexdigest() == expected


def fetch(paper, directory):
    source = paper["source"]
    edition, expected = source["versioned_arxiv_id"], source["sha256"]
    filename = edition.replace("/", "__") + ".pdf"
    target = directory / filename
    if matches(target, expected):
        print(f"verified existing {edition} {expected}")
        return
    with TemporaryDirectory(dir=directory) as tmp:
        subprocess.run(["qatlas", "parser", edition, "-o", tmp], check=True)
        pdf = Path(tmp) / filename
        if not matches(pdf, expected):
            raise ValueError(f"{edition}: downloaded PDF differs from the frozen SHA-256 {expected}")
        pdf.replace(target)
    print(f"verified {edition} {expected}")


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
