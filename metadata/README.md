# Reading Qatlib Metadata

For a released Qatlib commit, open the matching
[Qatlib Metadata release](https://github.com/quantum-atlas-ai/qatlib-metadata/releases)
tagged `qatlib-<full Qatlib commit SHA>`. Its `metadata-pairing.json` identifies
the exact Qatlib and Metadata commits and the digests of the published files.
On the portal, `site-release.json` records the paired Qatlib commit in
`revision`. A separate `portal_revision` identifies the page source.

Install the shared package from that Metadata checkout to read the v4 Paper,
Unit and theorem records. Each Paper links source claims and supplemental
results to Lean declarations. Its coverage assessments describe mathematical
content, asymptotic bounds, circuit realization and resource estimates
independently. Each applicable dimension records the source target, proved
scope and remaining gaps. N/A requires a reason why the source has no
applicable target.

Follow the [paper contribution guide](../.agents/skills/qatlib-public-paper-intake/SKILL.md)
to prepare a digest-bound proposal outside the Lean checkout. Maintainers
review the evidence and publish accepted records in Qatlib Metadata.
