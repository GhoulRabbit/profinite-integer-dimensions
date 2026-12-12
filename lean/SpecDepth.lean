import SpecGrid
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

variable {F : Type*} [Zero F]

def Deep (n : ℕ) (v : Bank F) : Prop :=
  (∀ i a b, i + a + b < n → v.first i a b = 0) ∧
  (∀ i j a b, i + j + a + b + 1 < n → v.middle i j a b = 0) ∧
  ∀ i j k a b, 2*i + j + k + a + b + 2 < n → v.last i j k a b = 0

variable {n : ℕ} {v : Bank F}

theorem raises (h : Deep n v) :
    Deep (n+1) (stepX v) ∧ Deep (n+1) (stepZ v) ∧ Deep (n+1) (cross v) ∧
    Deep (n+1) (stepA v) ∧ Deep (n+1) (stepB v) := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals intros; simp only [stepX,stepZ,cross,stepA,stepB]
  all_goals split
  all_goals first | rfl | exact a _ _ _ (by omega) | exact b _ _ _ _ (by omega) |
    exact c _ _ _ _ _ (by omega)

theorem shift_regular :
    Regular (stepX v) ∧ Regular (stepZ v) ∧ Regular (cross v) := by
  refine ⟨?_,?_,?_⟩
  · intro i j a b h
    simp [stepX,not_le.mpr h]
  · intro i j a b h
    rfl
  · intro i j a b h
    simp [cross,show j ≠ 0 by omega]

theorem regular_ab (h : Regular v) : Regular (stepA v) ∧ Regular (stepB v) := by
  constructor
  · intro i j a b e
    simp [stepA,h _ _ _ _ e]
  · intro i j a b e
    simp [stepB,h _ _ _ _ e]

end DensitySpectrum

#print axioms DensitySpectrum.raises
#print axioms DensitySpectrum.shift_regular
#print axioms DensitySpectrum.regular_ab
