import SpecRemainder
import SpecTransfer
import SpecOverlap
import SpecPrime
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum
/-- At any fixed depth the same binary selection works for every pair
of log-index sequences satisfying the displayed remainder estimates. -/
theorem realization (q : Seq) (h : ∀ n, 0 ≤ q n ∧ q n ≤ 1) (d : ℕ) :
    ∃ f : Seq, (∀ n, f n = 0 ∨ f n = 1) ∧ (∀ n, n % 2 ≠ 0 → f n = 0) ∧
    ∀ A B : Seq, IndexBounds f d A B →
      liminf (fun n => A n / B n) atTop = liminf q atTop ∧
      limsup (fun n => A n / B n) atTop = limsup q atTop := by
  obtain ⟨a,b,l,u⟩ := transfer q h d
  refine ⟨chosen q d,a,b,?_⟩
  intro A B r
  have v : unit (fun n => A n / B n) := by
    filter_upwards [r.within] with n hn
    rcases (hn.1.trans hn.2).eq_or_lt with e|e
    · simp [← e]
    exact ⟨div_nonneg hn.1 e.le,(div_le_one e).2 hn.2⟩
  have p := chosen_bounds q h d
  obtain ⟨g,t⟩ := same_ends v (share_unit d p) (index_limit d p r)
  exact ⟨g.trans l,t.trans u⟩

end DensitySpectrum

#print axioms DensitySpectrum.realization
