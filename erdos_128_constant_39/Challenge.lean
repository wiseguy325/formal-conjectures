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

public import Mathlib

@[expose] public section

namespace Erdos128

/-- Unconditional all-`n` `1/39` sparse-halves theorem for Erdős Problem #128:
if every induced subgraph of `G` on at least `⌊n/2⌋` vertices (`2 * |V'| + 1 ≥ n`) has more than
`n^2 / 39` edges, then `G` contains a triangle. -/
theorem erdos_128_constant_39 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      39 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  sorry

end Erdos128
