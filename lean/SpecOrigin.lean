import SpecProduce
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

variable {F : Type*} [Zero F]

def head (n : ℕ) (c : F) : Bank F where
  first i a b := if i = n ∧ a = 0 ∧ b = 0 then c else 0
  middle _ _ _ _ := 0
  last _ _ _ _ _ := 0

def singleton (n : ℕ) (c : F) (i : ℕ) := if i = n then c else 0

theorem head_next (n : ℕ) (c : F) : stepX (head n c) = head (n+1) c := by
  simp only [stepX,head,ite_self]
  congr 1
  funext i a b
  split_ifs <;> first | rfl | omega

theorem from_root (c : F) (n : ℕ) : Reach (startLamp c) n (head n c) := by
  induction n with
  | zero => exact Reach.base
  | succ n ih => rw [← head_next]; exact ih.x

theorem first_cross (n : ℕ) (c : F) :
    cross (head n c) = seed (singleton n c) := by
  simp only [cross,head,seed,ite_self]
  congr 1
  funext i j a b
  simp only [singleton]
  split_ifs <;> first | rfl | omega

theorem via_middle (c : F) (n : ℕ) :
    Reach (startLamp c) (n+1) (seed (singleton n c)) := by
  rw [← first_cross]
  exact (from_root c n).y

theorem reach_trans {u v w : Bank F} {n m : ℕ} (x : Reach u n v)
    (y : Reach v m w) : Reach u (n+m) w := by
  induction y with
  | base => exact x
  | x _ ih => exact ih.x
  | y _ ih => exact ih.y
  | z _ ih => exact ih.z
  | a _ ih => exact ih.a
  | b _ ih => exact ih.b

/-- Ambient degree counts every step, including the address of the selected branch. -/
theorem from_origin (c : F) (i j k a b : ℕ) :
    Reach (startLamp c) (2*i+j+k+a+b+2) (atom i j k a b c) := by
  have r := reach_trans (via_middle c i) (from_seed (singleton i c) i j k a b)
  rw [show 2*i+j+k+a+b+2 = i+1+(i+1+j+k+a+b) by omega]
  simpa only [singleton,ite_true] using r

theorem exact_cost (c : F) (i j k a b n : ℕ) (hc : c ≠ 0)
    (h : Reach (startLamp c) n (atom i j k a b c)) : n ≤ 2*i+j+k+a+b+2 := by
  by_contra! q
  have e := (reach_deep h).2.2 i j k a b q
  simp [atom,hc] at e

end DensitySpectrum

#print axioms DensitySpectrum.head_next
#print axioms DensitySpectrum.from_root
#print axioms DensitySpectrum.first_cross
#print axioms DensitySpectrum.via_middle
#print axioms DensitySpectrum.reach_trans
#print axioms DensitySpectrum.from_origin
#print axioms DensitySpectrum.exact_cost
