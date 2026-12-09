# Cross-repository verification receipts / 跨仓验证回执

## English

Qatlib's normal required validation is Build (warnings as errors), Lint, independent Axiom Audit and its negative fixtures. A periodic fresh kernel replay is a separate public, GitHub-hosted workflow. A successful green label, a cache hit, or an unsigned evidence artifact alone does not replace mathematical validation.

Optional cross-repository reuse is fail closed. A Staging protected main workflow dispatch with `export_registry=true` produces actual gate evidence, a complete compiled module inventory and exact Lake archive mapping, and a complete declaration registry. A signing authority must be explicitly configured by the maintainer:

- Staging secret `QATLIB_STAGE_RECEIPT_SIGNING_KEY`: Ed25519 private key, restricted to trusted Staging infrastructure. Never put it in source, a PR or an artifact.
- Staging and Public variable `QATLIB_STAGE_RECEIPT_PUBLIC_KEY`: independently approved corresponding PEM public key.
- Staging and Public variable `QATLIB_STAGE_RECEIPT_PLATFORM`: independent exact compiler/platform policy (system, machine, libc, lean_version), matching the actual trusted producer.

Only after the exact Staging source tree is already in an authorized same-repository Public release branch, open PR or Public main, the maintainer may run Staging's **Publish verified Staging receipt** workflow with the successful actual producer run ID, exact Stage SHA and exact Public SHA and its canonical branch or PR. It checks the producer, signature, source tree, complete audit and declaration registry binding, then publishes only the signed verification receipt and signature under an immutable tree-keyed R2 path. No private keys, raw logs or registry are uploaded by this workflow.

Public candidate and actual main each independently verify the signature, exact Git source tree, all compiler/dependency/audit driver and allowlist identities, complete mapping and all actual archive bytes. It can fetch only missing signed root archives from the published cache, independently checking each SHA256 before installing it; it does not materialize Lean or shared-library dependencies. On a warm reader nothing is downloaded. This avoids recomputing the same proofs. Missing trust configuration, changed tree, missing or corrupt archive, incompatible platform, wrong signature or unavailable receipt is a **miss**: full normal validation runs. Public's evidence artifact expressly identifies a reused Staging receipt; it is not a purported new local kernel run. Ordinary cache publication and Metadata pairing remain independent gates.

## 中文

正常数学验收保持 Build（warnings as errors）、Lint、独立 Axiom Audit 与真实负例。周期性 fresh Kernel Replay 独立运行，不阻塞常规发版。CI 绿灯、普通缓存命中、未签名回执均不构成跨仓复用依据。

Staging 管理者显式配置受保护的 Ed25519 签名私钥、两仓 independently approved 公钥与实际 compiler/platform policy 后，只有 Staging main 手动完整导出的真实验证回执可签名。正常 Public 候选及实际 main 必须分别验证签名、精确源码树、依赖/工具链/审计身份、完整 mapping 与实际本地 archive 字节。任何缺失、失配或篡改均执行普通全验证。

签名回执仅可在用户授权的 Public 源码已存在于同仓公开分支、公开 PR 或 main 后由 Staging 专用 workflow 上传；该 workflow 不上传私钥、原始日志或未发表声明库存，R2 位置按完整 Git tree 锁定并拒绝覆盖不同内容。复用回执不等于重新跑过 Public 内核，不改变 Metadata 配对、Cache 门禁、普通源码 Lint 或公开发版授权。
