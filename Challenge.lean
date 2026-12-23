/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Erdős Problem 1076, `ex₃(n, F₄) ~ n² / 6`: statement

The definitions below are verbatim copies of the formal-conjectures definitions used by
`FormalConjectures/ErdosProblems/1076.lean` at commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`,
and the theorem statement is a verbatim copy of `erdos_1076.variants.four` there.
Reference: <https://www.erdosproblems.com/1076>.
-/

@[expose] public section

/-! ## Definitions

Copied verbatim from google-deepmind/formal-conjectures at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, Copyright 2026 The Formal Conjectures
Authors): `Finset.ContainsSubgraph`, `Hypergraph.extremalNumber` and
`Hypergraph.configurationExtremalNumber` from
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`; `Erdos1076.ex` from
`FormalConjectures/ErdosProblems/1076.lean`. Only declarations needed by the statement are kept.
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Some `m` vertices span at least `k` edges. -/
def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ k ≤ #{e ∈ H | e ⊆ S}

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding `e` edges on `v` vertices (not necessarily induced). -/
noncomputable def configurationExtremalNumber (n r v e : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsSubgraph v e

end Hypergraph

open Filter Asymptotics

namespace Erdos1076

/--
$\mathrm{ex}_3(n,\mathcal{F}_k)$, where $\mathcal{F}_k$ is the family of all $3$-uniform
hypergraphs with $k$ vertices and $k-2$ edges: the maximum number of edges of a $3$-uniform
hypergraph on $n$ vertices in which no $k$ vertices span at least $k-2$ edges.
-/
noncomputable abbrev ex (n k : ℕ) : ℕ :=
  Hypergraph.configurationExtremalNumber n 3 k (k - 2)

/--
Brown, Erdős, and Sós [BES73] proved that $\mathrm{ex}_3(n,\mathcal{F}_4)\sim \frac{n^2}{6}$.
-/
theorem erdos_1076.variants.four :
    (fun n : ℕ ↦ (ex n 4 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 6 := by
  sorry

end Erdos1076
