# Experiment 02 — Medieval Geomancy as Linear Algebra over $\mathbb{F}_2^4$

- **Lean 4 Proof:** [`GeomancyGF2.lean`](./GeomancyGF2.lean) (0 errors, 0 `sorry`s, zero dependencies)
- **Primary Traditions:** *ʿIlm al-Raml* / Renaissance *De Geomantia* 15-house shield chart

## Key Findings
Across all `65,536` (`16⁴`) possible four-Mother geomantic charts:
1. **`geomancy_judge_always_even`:** The Judge figure must always have even parity.
2. **`geomancy_odd_judge_impossible`:** None of the 8 odd-parity figures can ever legally appear as Judge—giving historians an exact mathematical detector for scribal errors or fabricated charts in manuscripts.
3. **Exact Uniformity:** Each of the 8 even figures occurs in exactly `8,192` charts (`65,536 / 8`).

```bash
lean GeomancyGF2.lean
```
