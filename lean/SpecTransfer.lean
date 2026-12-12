import SpecNormalize
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum
def chosen (q : Seq) (d : ℕ) := picks (q ∘ phase d)

variable (q : Seq) (h : ∀ n, 0 ≤ q n ∧ q n ≤ 1) (d : ℕ)

include h

theorem chosen_bounds (n : ℕ) : 0 ≤ chosen q d n ∧ chosen q d n ≤ parity n := by
  have s := (stretch q h d).stream
  unfold chosen parity
  split
  · rcases pick_binary s n with e|e <;> simp [e]
  · rename_i hn; simp [no_odd _ n hn]

theorem transfer :
    (∀ n, chosen q d n = 0 ∨ chosen q d n = 1) ∧
    (∀ n, n % 2 ≠ 0 → chosen q d n = 0) ∧
    liminf (share (chosen q d) d) atTop = liminf q atTop ∧
    limsup (share (chosen q d) d) atTop = limsup q atTop := by
  have a := stretch q h d
  have p := stretch_blocks a
  have s := chosen_bounds q h d
  have v := share_unit d s
  refine ⟨pick_binary a.stream, no_odd _, ?_⟩
  obtain ⟨a₁,a₂⟩ := smooth_ends p
  obtain ⟨b₁,b₂⟩ := same_ends (half_eventual v) (layer_unit d p.bits) (share_error d s)
  obtain ⟨c₁,c₂⟩ := half_ends v
  obtain ⟨d₁,d₂⟩ := half_ends (x:=q) (Eventually.of_forall h)
  have l := c₁.symm.trans (b₁.trans (a₁.trans d₁))
  have u := c₂.symm.trans (b₂.trans (a₂.trans d₂))
  constructor <;> linarith

end DensitySpectrum

#print axioms DensitySpectrum.chosen_bounds
#print axioms DensitySpectrum.transfer
