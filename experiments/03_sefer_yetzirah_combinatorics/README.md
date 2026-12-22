# Experiment 03 — *Sefer Yetzirah* as a Combinatorial Specification Manual

- **Lean 4 Proof:** [`SeferYetzirahCombinatorics.lean`](./SeferYetzirahCombinatorics.lean) (0 errors, 0 `sorry`s, zero dependencies)
- **Primary Text:** *Sefer Yetzirah* (SY 1:1, 2:4, 4:12)

## Key Formally Verified Results
1. **`sy_32_primitives_partition`:** `10` structural dimensions (*Sefirot belimah*) + `22` letters (`3` Mothers + `7` Doubles + `12` Simples) = `32` primitives.
2. **`sy_231_gates_and_462_wheel` & `sy_wheel_eulerian_necessity`:** The undirected `231`-Gate complete graph $K_{22}$ has odd degree `21` at every vertex—so **no single-pass Eulerian circuit exists** on the `231` undirected pairs. The directed forward-and-backward **`462`-arc wheel (*galgal*)** specified in SY 2:4 has `in-degree = out-degree = 21` at every vertex and **is Eulerian**.
3. **`sy_stones_and_houses_factorials`:** Verifies SY 4:12's exact factorial table from `2! = 2` through `7! = 5,040`, plus `22! = 1,124,000,727,777,607,680,000`.
4. **`sy_correspondence_tensor_counts`:** Verifies the `66`-entry `Olam × Shanah × Nefesh` 3-axis tensor + `2^7 = 128` Double-letter binary polarity states.

```bash
lean SeferYetzirahCombinatorics.lean
```
