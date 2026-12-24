# Authors & Acknowledgments

## Author & Maintainer
- **Anders Houlberg** — Ainders Math Lab, Copenhagen, Denmark (ORCID: `0009-0001-5943-3957`)

## AI-Assisted Workflow Disclosure
This formalization and its companion manuscript were directed, verified, and maintained by Anders Houlberg with assistance from AI formalization, numerical optimization, and automated code-auditing workflows. Lean 4.36.0 compiles and type-checks the entire formalization (`lake --wfail build Solution TammesBV` and `leanchecker --fresh -v Solution`), and two independent Rust kernels (`nanoda_bin` and `con-ron --verified`) independently check all four target theorems together with their complete exported dependency closures in `solution.ndjson`.
