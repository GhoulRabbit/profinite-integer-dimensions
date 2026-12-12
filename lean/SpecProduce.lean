import SpecPulse
import SpecDepth
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

variable {F : Type*} [Zero F]

def startLamp (c : F) : Bank F where
  first i a b := if i = 0 ∧ a = 0 ∧ b = 0 then c else 0
  middle _ _ _ _ := 0
  last _ _ _ _ _ := 0

inductive Reach (v : Bank F) : ℕ → Bank F → Prop
  | base : Reach v 0 v
  | x {n w} : Reach v n w → Reach v (n+1) (stepX w)
  | z {n w} : Reach v n w → Reach v (n+1) (stepZ w)
  | y {n w} : Reach v n w → Reach v (n+1) (cross w)
  | a {n w} : Reach v n w → Reach v (n+1) (stepA w)
  | b {n w} : Reach v n w → Reach v (n+1) (stepB w)

variable {n : ℕ} {v u : Bank F}

theorem reach_deep (h : Reach v n u) : Deep n u := by
  induction h with
  | base => simp [Deep]
  | x _ ih => exact (raises ih).1
  | z _ ih => exact (raises ih).2.1
  | y _ ih => exact (raises ih).2.2.1
  | a _ ih => exact (raises ih).2.2.2.1
  | b _ ih => exact (raises ih).2.2.2.2

theorem no_leak {S : Set ℕ} (s : Supports S v) (h : Reach v n u) : Supports S u := by
  induction h with
  | base => exact s
  | x _ ih => exact (active_shifts ih).1
  | z _ ih => exact (active_shifts ih).2.1
  | y _ ih => exact (active_shifts ih).2.2.1
  | a _ ih => exact (active_shifts ih).2.2.2.1
  | b _ ih => exact (active_shifts ih).2.2.2.2

theorem reach_loop (T : Bank F → Bank F)
    (e : ∀ {m : ℕ} {w}, Reach v m w → Reach v (m+1) (T w))
    (h : Reach v n u) (r : ℕ) : Reach v (n+r) (T^[r] u) := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact e ih

theorem from_seed (f : ℕ → F) (i j k a b : ℕ) :
    Reach (seed f) (i+1+j+k+a+b) (atom i j k a b (f i)) := by
  have e : Reach (seed f) i (signal f i) := by
    simpa only [zero_add,signal] using reach_loop stepX Reach.x (Reach.base (v:=seed f)) i
  rw [← pulse_eq]
  exact reach_loop stepB Reach.b (reach_loop stepA Reach.a
    (reach_loop stepZ Reach.z (reach_loop stepX Reach.x e.y j) k) a) b

end DensitySpectrum

#print axioms DensitySpectrum.reach_deep
#print axioms DensitySpectrum.no_leak
#print axioms DensitySpectrum.reach_loop
#print axioms DensitySpectrum.from_seed
