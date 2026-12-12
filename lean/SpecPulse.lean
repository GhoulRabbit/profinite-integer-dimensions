import SpecSelect
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

variable {F : Type*} [Zero F] (i j k a b : ℕ) (c : F)

theorem moveX :
    stepX (atom i j k a b c) = atom i (j+1) k a b c := by
  simp only [stepX,atom,ite_self]
  congr 1
  funext t u v x y
  split_ifs <;> first | rfl | omega

theorem runX (n : ℕ) :
    stepX^[n] (atom i j k a b c) = atom i (j+n) k a b c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,moveX,Nat.add_assoc]

theorem moveZ :
    stepZ (atom i j k a b c) = atom i j (k+1) a b c := by
  simp only [stepZ,atom,ite_self]
  congr 1
  funext t u v x y
  split_ifs <;> first | rfl | omega

theorem runZ (n : ℕ) :
    stepZ^[n] (atom i j k a b c) = atom i j (k+n) a b c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,moveZ,Nat.add_assoc]

theorem moveA :
    stepA (atom i j k a b c) = atom i j k (a+1) b c := by
  simp only [stepA,atom,ite_self]
  congr 1
  funext t u v x y
  split_ifs <;> first | rfl | omega

theorem runA (n : ℕ) :
    stepA^[n] (atom i j k a b c) = atom i j k (a+n) b c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,moveA,Nat.add_assoc]

theorem moveB :
    stepB (atom i j k a b c) = atom i j k a (b+1) c := by
  simp only [stepB,atom,ite_self]
  congr 1
  funext t u v x y
  split_ifs <;> first | rfl | omega

theorem runB (n : ℕ) :
    stepB^[n] (atom i j k a b c) = atom i j k a (b+n) c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,moveB,Nat.add_assoc]

def pulse (f : ℕ → F) (i j k a b : ℕ) : Bank F :=
  stepB^[b] (stepA^[a] (stepZ^[k] (stepX^[j] (cross (signal f i)))))

theorem pulse_eq (f : ℕ → F) :
    pulse f i j k a b = atom i j k a b (f i) := by
  simp only [pulse,select,runX,runZ,runA,runB,zero_add]

end DensitySpectrum

#print axioms DensitySpectrum.moveX
#print axioms DensitySpectrum.runX
#print axioms DensitySpectrum.moveZ
#print axioms DensitySpectrum.runZ
#print axioms DensitySpectrum.moveA
#print axioms DensitySpectrum.runA
#print axioms DensitySpectrum.moveB
#print axioms DensitySpectrum.runB
#print axioms DensitySpectrum.pulse_eq
