# Disproof of the Erdős–Simonovits Compactness Conjecture (`JSP-000465` / Erdős Problem #575)

A **clean-room, zero-`sorry`, kernel-verified Lean 4 (`v4.31.0`) formalization** of the disproof of the **Erdős–Simonovits compactness conjecture** (Erdős Problem #575, Justin Sun Prize catalog ID `JSP-000465`):

> **Theorem (`Erdos575.erdos_575_compactness_disproof`).**
> There exists a finite nonempty family $\mathcal{F}$ of **connected bipartite graphs**, each containing a cycle, such that:
> 1. $\mathrm{ex}(n, \mathcal{F}) \le 64 \cdot n^{21/16}$ for all $n \in \mathbb{N}$;
> 2. $\mathrm{ex}(n, H) \ge \frac{1}{400} \cdot n^{4/3}$ for every individual $H \in \mathcal{F}$ and all $n \ge 2000$;
> 3. Consequently, for every $H \in \mathcal{F}$ and every constant $C \in \mathbb{R}$,
>    $$C \cdot \mathrm{ex}(n, \mathcal{F}) < \mathrm{ex}(n, H)$$
>    for all sufficiently large $n$. In particular, no single $H \in \mathcal{F}$ satisfies $\mathrm{ex}(n, H) = O(\mathrm{ex}(n, \mathcal{F}))$.

## Mathematical Attribution & Disclosure

- **Conjecture:** P. Erdős and M. Simonovits (1982), *Compactness results in extremal graph theory* (Erdős Problem #575).
- **Connected bipartite counterexample proof:** An internal OpenAI model (2026), [`ten-proofs-oai.pdf`](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Theorem 1.1 (pp. 237–242).
- **Clean-room Lean 4.31.0 formalization:** **Lluis Eriksson** (`@lluiseriksson`, Independent Researcher, Östersund, Sweden, `editor@airr.science`), assisted by **Google Antigravity** (AI formalization assistant).
- **Self-contained symplectic quadrangle proofs:** Rather than relying on external literature citations for the generalized quadrangle $W(q)$ (e.g., Payne–Thas regularity/antiregularity), `Jsp000465/Quadrangle.lean` proves all required properties from scratch directly over $\mathbb{F}_q^4$ with the standard alternating form $\omega$, using a unified $2 \times 2$ symmetric matrix coordinate argument on disjoint totally isotropic 2-planes for both characteristic $2$ (`GaloisField 2 j`) and odd primes (`ZMod p`, via Bertrand's postulate).

## Repository Structure

| File | Description |
|---|---|
| `Jsp000465/Defs.lean` | Core definitions (`ContainsSubgraph`, `IsBipartite`, `HasCycle`, `exFamily`, `exGraph`), padding lemma (`pad_preserves_free`), templates `C4`, `C6`, `S2`, `S3`, `J0`, `K0`, admissible quotients `AdmissibleJ`/`AdmissibleK`, compressed finite family `familyGraph`, and proof that every member is connected, bipartite, and contains a cycle (`familyGraph_props`). |
| `Jsp000465/UpperBound.lean` | Elementary max-cut + minimum-degree pruning, girth $\ge 8$ tree-neighborhood degree bound, codegree relation `rel`, cubic power-mean bound in pure `ℕ`, `J`-freeness triple bound, `K`-freeness vertex cover, and Proposition 3.4: `ex(n, F) ≤ 64 · n^(21/16)`. |
| `Jsp000465/Quadrangle.lean` | Self-contained symplectic generalized quadrangle `WGraph K` on `Fin 4 → K`: exact vertex count $2(q+1)(q^2+1)$ and edge count $(q+1)^2(q^2+1)$, girth $\ge 8$, no `J`-pattern on points (any field), unified $2\times 2$ coordinate proof of `J`-freeness in char $2$ (`GaloisField 2 j`) and `K`-freeness for odd primes (`ZMod p`), Bertrand's postulate density, and Proposition 4.3: `ex(n, H) ≥ (1/400) · n^(4/3)` for all $H \in \mathcal{F}$ and $n \ge 2000$. |
| `Jsp000465/Main.lean` | Flagship theorems `Erdos575.erdos_575_power_gap` and `Erdos575.erdos_575_compactness_disproof`. |
| `Jsp000465/Audit.lean` | Kernel axiom audit (`#print axioms`). |

## Verification

Tested with **Lean `v4.31.0`** and official **Mathlib `v4.31.0`** (zero extra dependencies):

```bash
lake build
lake env lean Jsp000465/Audit.lean
```

Verified output:
```text
Build completed successfully (3111 jobs).
'Erdos575.erdos_575_power_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos575.erdos_575_compactness_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **0 errors, 0 warnings**
- **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms**
- **Strict standard Lean axioms only:** `[propext, Classical.choice, Quot.sound]`

## License

- Lean source code: **MIT License** (`LICENSE`).
- Documentation: **CC-BY-4.0**.
