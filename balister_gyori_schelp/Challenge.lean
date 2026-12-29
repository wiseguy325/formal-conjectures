/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Balister–Győri–Schelp Conjecture (Challenge)

Statement of `Arxiv.2607.08630.balister_gyori_schelp_conjecture` matching
`FormalConjectures/Arxiv/2607.08630/BalisterGyoriSchelp.lean` (with the namespace
renamed from `Arxiv.«2607.08630»` to `Arxiv2607_08630` and `𝔽₂` inlined from
`FormalConjecturesForMathlib/Data/ZMod/Fp.lean`).
-/

@[expose] public section

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- `𝔽₂ n` is the vector space $\mathbb{F}_2^n$. -/
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

namespace Arxiv2607_08630

/--
The **Balister–Győri–Schelp conjecture** ([Conjecture 1](https://arxiv.org/pdf/2607.08630#page=6)):
for $s \ge 2$, every zero-sum list of $2^{s-1}$ nonzero vectors in $\mathbb{F}_2^s$ is the
prescribed-difference profile of a perfect matching of $\mathbb{F}_2^s$.

The equivalence $e$ indexes the two endpoints of each pair and ensures that the pairs are disjoint
and exhaust the ambient vector space.
-/
theorem balister_gyori_schelp_conjecture (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ 𝔽₂ s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  sorry

end Arxiv2607_08630
