import SpecGrid
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

variable {F : Type*} [Zero F]

def seed (f : ℕ → F) : Bank F where
  first _ _ _ := 0
  middle i j a b := if j = 0 ∧ a = 0 ∧ b = 0 then f i else 0
  last _ _ _ _ _ := 0

def signal (f : ℕ → F) (n : ℕ) := stepX^[n] (seed f)

theorem seed_support (f : ℕ → F) :
    Supports {i | f i ≠ 0} (seed f) ∧ Regular (seed f) := by
  simp only [Supports, Regular, seed, Set.mem_ofPred_eq, not_not]
  refine ⟨⟨by simp,?_,by simp⟩,?_⟩
  · intro i j a b h
    simp [h]
  · intro i j a b h
    simp [show j ≠ 0 by omega]

theorem wait_first (f : ℕ → F) (n i a b : ℕ) : (signal f n).first i a b = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [signal,Function.iterate_succ_apply']
    change (stepX (signal f n)).first i a b = 0
    simp [stepX,ih]

theorem wait_middle (f : ℕ → F) (n i j a b : ℕ) :
    (signal f n).middle i j a b =
      if j = n ∧ j ≤ i ∧ a = 0 ∧ b = 0 then f i else 0 := by
  induction n generalizing j with
  | zero =>
    change (seed f).middle i j a b = _
    by_cases e : j = 0 <;> simp [seed,e]
  | succ n ih =>
    rw [signal,Function.iterate_succ_apply']
    change (stepX (signal f n)).middle i j a b = _
    simp only [stepX,ih]
    split_ifs <;> first | rfl | omega

def atom (i j k a b : ℕ) (c : F) : Bank F where
  first _ _ _ := 0
  middle _ _ _ _ := 0
  last t u v x y := if t = i ∧ u = j ∧ v = k ∧ x = a ∧ y = b then c else 0

/-- One word recovers exactly one coordinate of the infinite seed. -/
theorem select (f : ℕ → F) (n : ℕ) :
    cross (signal f n) = atom n 0 0 0 0 (f n) := by
  unfold cross atom
  congr 1
  · funext i j a b
    simp [wait_first]
  · funext i j k a b
    by_cases h : i = n
    · simp [wait_middle,h,ite_and]
    · simp [wait_middle,h]

end DensitySpectrum

#print axioms DensitySpectrum.seed_support
#print axioms DensitySpectrum.wait_first
#print axioms DensitySpectrum.wait_middle
#print axioms DensitySpectrum.select
