import SpecAverage
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

variable (f : Seq) (c E : ℝ) (N : ℕ)

/-- An affine lower bound for ordinary prefix sums survives each
extra coordinate with a boundary error of one degree less. -/
theorem smooth_lo (h : ∀ m ≤ N, c*m - E ≤ total f m)
    (d : ℕ) (n : ℕ) (hn : n ≤ N) :
    c * vol (d+1) n - E * vol d n ≤ foldSum f (d+1) n := by
  induction d generalizing n with
  | zero =>
    rw [vol_one,vol_zero,mul_one]
    exact h n hn
  | succ d ih =>
    rw [vol_next,vol_next d n]
    unfold total
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    rw [foldSum]
    unfold total
    exact Finset.sum_le_sum fun i b => ih i ((Finset.mem_range.1 b).le.trans hn)

theorem smooth_hi (h : ∀ m ≤ N, total f m ≤ c*m + E)
    (d : ℕ) (n : ℕ) (hn : n ≤ N) :
    foldSum f (d+1) n ≤ c * vol (d+1) n + E * vol d n := by
  induction d generalizing n with
  | zero =>
    rw [vol_one,vol_zero,mul_one]
    exact h n hn
  | succ d ih =>
    rw [vol_next,vol_next d n]
    unfold total
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    rw [foldSum]
    unfold total
    exact Finset.sum_le_sum fun i b => ih i ((Finset.mem_range.1 b).le.trans hn)

def layer (f : Seq) (d : ℕ) (n : ℕ) := foldSum f (d+1) n / vol (d+1) n

def edge (d n : ℕ) : ℝ := (d+1:ℝ)/((n:ℝ)-d)

theorem edge_ratio (d n : ℕ) (h : d < n) :
    vol d n / vol (d+1) n = edge d n := by
  have l : (d:ℝ) < n := by exact_mod_cast h
  unfold edge
  rw [div_eq_div_iff (vol_pos _ _ h).ne' (sub_pos.2 l).ne', mul_comm (vol d n)]
  exact (vol_identity d n).symm

theorem charge (h : ∀ m ≤ N, |total f m - c*m| ≤ E)
    (d : ℕ) (hd : d < N) : |layer f d N - c| ≤ E * edge d N := by
  have a := smooth_lo f c E N (fun m hm => by linarith [(abs_le.mp (h m hm)).1]) d N le_rfl
  have b := smooth_hi f c E N (fun m hm => by linarith [(abs_le.mp (h m hm)).2]) d N le_rfl
  have p := vol_pos (d+1) N hd
  unfold layer
  rw [← edge_ratio d N hd, ← mul_div_assoc, div_sub' p.ne',abs_div,abs_of_pos p]
  apply div_le_div_of_nonneg_right _ p.le
  rw [abs_le]
  constructor <;> linarith

end DensitySpectrum

#print axioms DensitySpectrum.smooth_lo
#print axioms DensitySpectrum.smooth_hi
#print axioms DensitySpectrum.edge_ratio
#print axioms DensitySpectrum.charge
