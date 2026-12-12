# P003: Decadic_100_Report

- **Author:** Robert Edward Grant (The Institute for Unified Mathematics)
- **Written Date:** 2026-12-04
- **Manuscript Length:** 2 pages
- **Formal Verification:** Lean (version 4.20.0, commit v4.20.0, Release) · **5 proved theorems** · 0 `sorry` · 0 open gaps
- **SHA-256 Digest:** `8903823461bbad3aa2972f081d902c0b2fbea3a287a704a71182fa30a3b33eea`

## Abstract
A test of 100 numbers checks whether a square-root-based estimate can find their prime factors. The estimate alone misses the exact midpoint; a subsequent square search recovers all pairs.

## Reproduce Verification
```bash
lean P003_Lean4_Proof.lean
```
