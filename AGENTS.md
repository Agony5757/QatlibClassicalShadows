# Qatlib Classical Shadows

本仓是万篇计划的个人批次仓，范围以 `workflow/batch.json` 为准。后续批次各有独立仓库。公开 Qatlib 和正式 Metadata 作为固定的只读输入。

本地 Lean 和 Lake 通过 `qatlib-env` 执行。保留 `autoImplicit = false`、`warningAsError = true`，以及 `propext`、`Classical.choice`、`Quot.sound` 公理白名单。验收包括独立普通消费者和公理闭包检查。

复审证据记录固定原文、声明类型、适用条件和剩余义务。以实际编译回执更新批次状态。
