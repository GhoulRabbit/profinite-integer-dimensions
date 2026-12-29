import SpecAverage
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

/-- Spread the fractional input over the even positions and update by a
single carry. We realize integer increments without resetting the carry. -/
def thick (r : Seq) : Seq := fun n => if n % 2 = 0 then r n else 0

def sums (r : Seq) (m : ℕ) : ℝ := ⌊total (thick r) m⌋

def picks (r : Seq) : Seq := fun n => sums r (n+1) - sums r n

variable {r : Seq}

theorem thick_bits (a : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (n : ℕ) :
    0 ≤ thick r n ∧ thick r n ≤ 1 := by
  unfold thick
  split
  · exact a n
  · simp

theorem total_next (f : Seq) (n : ℕ) : total f (n+1) = total f n + f n :=
  Finset.sum_range_succ f n

theorem total_picks (r : Seq) (m : ℕ) : total (picks r) m = sums r m := by
  induction m with
  | zero => simp [sums,total]
  | succ m ih => rw [total_next,ih,picks]; ring

theorem no_odd (r : Seq) (m : ℕ) (h : m%2 ≠ 0) : picks r m = 0 := by
  simp [picks,sums,total_next,thick,h]

theorem pick_binary (a : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (n : ℕ) :
    picks r n = 0 ∨ picks r n = 1 := by
  have u := thick_bits a n
  have lo := Int.floor_mono (show total (thick r) n ≤ total (thick r) (n+1) by
    rw [total_next]; exact le_add_of_nonneg_right u.1)
  have hi := Int.floor_mono (show total (thick r) (n+1) ≤ total (thick r) n + 1 by
    rw [total_next]; exact add_le_add_right u.2 _)
  rw [Int.floor_add_one] at hi
  unfold picks sums
  rcases (show ⌊total (thick r) (n+1)⌋ = ⌊total (thick r) n⌋ ∨
      ⌊total (thick r) (n+1)⌋ = ⌊total (thick r) n⌋ + 1 by omega) with e|e
  · exact Or.inl (by rw [e]; simp)
  · exact Or.inr (by rw [e]; push_cast; ring)

theorem pick_error (r : Seq) (m : ℕ) :
    total (thick r) m - 1 ≤ total (picks r) m ∧ total (picks r) m ≤ total (thick r) m := by
  rw [total_picks,sums]
  exact ⟨by linarith [Int.lt_floor_add_one (total (thick r) m)],Int.floor_le _⟩

end DensitySpectrum

#print axioms DensitySpectrum.thick_bits
#print axioms DensitySpectrum.total_next
#print axioms DensitySpectrum.total_picks
#print axioms DensitySpectrum.no_odd
#print axioms DensitySpectrum.pick_binary
#print axioms DensitySpectrum.pick_error
