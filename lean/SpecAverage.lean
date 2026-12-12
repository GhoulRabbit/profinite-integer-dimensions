import SpecWeight
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

/-- Repeated cumulative sums model unrestricted tails of a fixed number
of coordinates. At level d we sum over j less than n, d times. -/
def foldSum (f : Seq) : ℕ → Seq
  | 0 => f
  | d+1 => total (foldSum f d)

def flat : Seq := fun _ => 1

def vol (d : ℕ) : Seq := foldSum flat d

theorem vol_zero (n : ℕ) : vol 0 n = 1 := rfl

theorem vol_next (d n : ℕ) : vol (d+1) n = total (vol d) n := rfl

theorem fold_mono {f g : Seq} (h : ∀ n, f n ≤ g n) (d n : ℕ) :
    foldSum f d n ≤ foldSum g d n := by
  induction d generalizing n with
  | zero => exact h n
  | succ d ih => simp only [foldSum,total]; exact Finset.sum_le_sum fun i _ => ih i

theorem fold_nonneg {f : Seq} (h : ∀ n, 0 ≤ f n) (d n : ℕ) : 0 ≤ foldSum f d n := by
  induction d generalizing n with
  | zero => exact h n
  | succ d ih => simp only [foldSum,total]; exact Finset.sum_nonneg fun i _ => ih i

theorem vol_nonneg (d n : ℕ) : 0 ≤ vol d n :=
  fold_nonneg (f:=flat) (fun _ => zero_le_one) d n

theorem vol_pos (d n : ℕ) (h : d ≤ n) : 0 < vol d n := by
  induction d generalizing n with
  | zero => exact zero_lt_one
  | succ d ih =>
    rw [vol_next]
    exact Finset.sum_pos' (fun i _ => vol_nonneg d i)
      ⟨d,Finset.mem_range.mpr h,ih d le_rfl⟩

theorem vol_inc (d : ℕ) : Monotone (vol d) := by
  cases d with
  | zero => exact monotone_const
  | succ d =>
    intro m n e
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono e) fun i _ _ => vol_nonneg d i

theorem vol_rec (d n : ℕ) :
    vol (d+1) (n+1) = vol (d+1) n + vol d n := Finset.sum_range_succ _ _

theorem vol_one (n : ℕ) : vol 1 n = (n:ℝ) := by
  simp [vol_next,total,vol_zero]

theorem vol_identity (d n : ℕ) :
    (d+1:ℝ) * vol (d+1) n = ((n:ℝ)-d) * vol d n := by
  induction d generalizing n with
  | zero => simp [vol_one,vol_zero]
  | succ d ih =>
    induction n with
    | zero => simp [vol_next,total]
    | succ n e =>
      rw [vol_rec, vol_rec d n]
      push_cast
      have p := ih n
      push_cast at e
      linarith

end DensitySpectrum

#print axioms DensitySpectrum.vol_zero
#print axioms DensitySpectrum.vol_next
#print axioms DensitySpectrum.fold_mono
#print axioms DensitySpectrum.fold_nonneg
#print axioms DensitySpectrum.vol_nonneg
#print axioms DensitySpectrum.vol_pos
#print axioms DensitySpectrum.vol_inc
#print axioms DensitySpectrum.vol_rec
#print axioms DensitySpectrum.vol_one
#print axioms DensitySpectrum.vol_identity
