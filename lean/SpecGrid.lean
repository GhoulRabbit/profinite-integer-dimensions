import SpecLimits
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

/-- Three layers of lamps. The two final indices in every layer record
the two independent shifts common to the entire representation. -/
structure Bank (F : Type*) where
  first : ℕ → ℕ → ℕ → F
  middle : ℕ → ℕ → ℕ → ℕ → F
  last : ℕ → ℕ → ℕ → ℕ → ℕ → F

variable {F : Type*} [Zero F]

def stepX (v : Bank F) : Bank F where
  first i a b := if i = 0 then 0 else v.first (i-1) a b
  middle i j a b := if 0 < j ∧ j ≤ i then v.middle i (j-1) a b else 0
  last i j k a b := if j = 0 then 0 else v.last i (j-1) k a b

def stepZ (v : Bank F) : Bank F where
  first _ _ _ := 0
  middle _ _ _ _ := 0
  last i j k a b := if k = 0 then 0 else v.last i j (k-1) a b

def cross (v : Bank F) : Bank F where
  first _ _ _ := 0
  middle i j a b := if j = 0 then v.first i a b else 0
  last i j k a b := if j = 0 ∧ k = 0 then v.middle i i a b else 0

def stepA (v : Bank F) : Bank F where
  first i a b := if a = 0 then 0 else v.first i (a-1) b
  middle i j a b := if a = 0 then 0 else v.middle i j (a-1) b
  last i j k a b := if a = 0 then 0 else v.last i j k (a-1) b

def stepB (v : Bank F) : Bank F where
  first i a b := if b = 0 then 0 else v.first i a (b-1)
  middle i j a b := if b = 0 then 0 else v.middle i j a (b-1)
  last i j k a b := if b = 0 then 0 else v.last i j k a (b-1)

def Regular (v : Bank F) : Prop := ∀ i j a b, i < j → v.middle i j a b = 0

def Supports (S : Set ℕ) (v : Bank F) : Prop :=
  (∀ i a b, v.first i a b = 0) ∧
  (∀ i j a b, i ∉ S → v.middle i j a b = 0) ∧
  ∀ i j k a b, i ∉ S → v.last i j k a b = 0

variable {S : Set ℕ} {v : Bank F}

theorem active_shifts (h : Supports S v) :
    Supports S (stepX v) ∧ Supports S (stepZ v) ∧ Supports S (cross v) ∧
    Supports S (stepA v) ∧ Supports S (stepB v) := by
  obtain ⟨a,b,c⟩ := h
  simp [Supports,stepX,stepZ,cross,stepA,stepB,a]
  refine ⟨⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,?_,?_⟩
  all_goals intros
  all_goals first | exact b _ _ _ _ (by assumption) | exact c _ _ _ _ _ (by assumption)

theorem xz_comm (v : Bank F) :
    stepX (stepZ v) = stepZ (stepX v) := by
  suffices (fun i j k a b => if j = 0 then (0:F) else
        if k = 0 then 0 else v.last i (j-1) (k-1) a b) =
      (fun i j k a b => if k = 0 then (0:F) else
        if j = 0 then 0 else v.last i (j-1) (k-1) a b) by
    simp [stepX,stepZ,this]
  funext i j k a b
  split <;> split <;> simp_all

end DensitySpectrum

#print axioms DensitySpectrum.active_shifts
#print axioms DensitySpectrum.xz_comm
