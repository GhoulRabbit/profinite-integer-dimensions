import SpecOrigin
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum
def offset (m k n : ℕ) := if k ≤ n then n-k else n+m-k

theorem shift_index {m k n : ℕ} (hm : 18 < m) (hk : k ≤ 9) (hn : n < m) :
    offset m k n < m ∧ (offset m k n + k) % m = n := by
  unfold offset
  split
  · rename_i h
    rw [Nat.sub_add_cancel h,Nat.mod_eq_of_lt hn]
    omega
  · rw [Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt hn]
    omega

variable {G : Type*} [Group G]

def packet (g : ℕ → G) (n : ℕ) := if n = 0 ∨ (5 ≤ n ∧ n ≤ 9) then g n else 1

def bracket (a b : G) := a * b * a⁻¹ * b⁻¹

/-- A translate isolates a single commutator for any group, including
the boundary case where all entries following the overlap equal one. -/
theorem isolated (g : ℕ → G) {m k n : ℕ} (hm : 18 < m)
    (lo : 5 ≤ k) (hi : k ≤ 9) (hn : n < m) :
    bracket (packet g n) (packet g (offset m k n)) =
    if n = k then bracket (g k) (g 0) else 1 := by
  by_cases e : n = k
  · subst n
    simp [packet,offset,lo,hi]
  rw [ite_eq_right e]
  by_cases a : n = 0 ∨ (5 ≤ n ∧ n ≤ 9)
  · have b : ¬ (offset m k n = 0 ∨ (5 ≤ offset m k n ∧ offset m k n ≤ 9)) := by
      unfold offset
      split <;> omega
    simp [packet,b,bracket]
  · simp [packet,a,bracket]

end DensitySpectrum

#print axioms DensitySpectrum.shift_index
#print axioms DensitySpectrum.isolated
