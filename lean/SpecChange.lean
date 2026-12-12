import SpecLimits
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

/-- Passing to the repeated sequence indexed by a counting function. -/
theorem onto_at_top (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hit : ∀ᶠ k in atTop, ∃ n, f n = k) : map f atTop = atTop := by
  apply le_antisymm hf
  intro s hs
  change ∀ᶠ k in atTop, k ∈ s
  have a : ∀ᶠ n in atTop, f n ∈ s := hs
  obtain ⟨N,h⟩ := eventually_atTop.1 a
  filter_upwards [hit, eventually_gt_atTop ((Finset.range N).sup f)] with k e b
  obtain ⟨n,rfl⟩ := e
  exact h n (le_of_not_gt fun r => not_le_of_gt b (Finset.le_sup (f:=f) (Finset.mem_range.2 r)))

theorem repeats (x : Seq) (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hit : ∀ᶠ k in atTop, ∃ n, f n = k) :
    liminf (x ∘ f) atTop = liminf x atTop ∧ limsup (x ∘ f) atTop = limsup x atTop := by
  have e := onto_at_top f hf hit
  constructor
  · change limsInf (map (x ∘ f) atTop) = limsInf (map x atTop)
    rw [← map_map, e]
  · change limsSup (map (x ∘ f) atTop) = limsSup (map x atTop)
    rw [← map_map, e]

theorem vanishing {x y : Seq} (hy : Tendsto y atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, |x n| ≤ y n) : Tendsto x atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero x).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy
    (Eventually.of_forall fun _ => abs_nonneg _) e

end DensitySpectrum

#print axioms DensitySpectrum.onto_at_top
#print axioms DensitySpectrum.repeats
#print axioms DensitySpectrum.vanishing
