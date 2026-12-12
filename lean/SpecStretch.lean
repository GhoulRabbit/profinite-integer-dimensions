import SpecWalls
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

def walls (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (j+2)*(walls d j + 2)+d

theorem wall_inc (d : ℕ) : StrictMono (walls d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [walls, Nat.add_mul]
  omega

theorem wall_growth (d : ℕ) : Tendsto (walls d) atTop atTop := (wall_inc d).tendsto_atTop

theorem wall_cost (d : ℕ) :
    Tendsto (fun j => (walls d j + 2 : ℝ) * edge d (walls d (j+1))) atTop (𝓝 0) := by
  have t : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop a)] with j h
    exact h.trans (le_add_of_nonneg_right (by norm_num))
  have v := (tendsto_const_nhds (x:=(d+1:ℝ))).div_atTop t
  refine v.congr' (Eventually.of_forall fun j => ?_)
  change (d+1:ℝ)/(j+2) = (walls d j + 2 : ℝ) * edge d (walls d (j+1))
  rw [edge,walls]
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem reaches (d n : ℕ) : ∃ j, n < walls d (j+1) :=
  ⟨n,(Nat.lt_succ_self _).trans_le ((wall_inc d).id_le _)⟩

def phase (d n : ℕ) := Nat.find (reaches d n)

theorem phase_end (d n : ℕ) : n < walls d (phase d n+1) := Nat.find_spec (reaches d n)

theorem phase_lower (d k n : ℕ) (h : walls d k ≤ n) : k ≤ phase d n := by
  by_contra! hn
  exact not_lt.2 (((wall_inc d).monotone hn).trans h) (phase_end d n)

theorem phase_exact (d j n : ℕ) (l : walls d j ≤ n) (h : n < walls d (j+1)) :
    phase d n = j := le_antisymm (Nat.find_min' (reaches d n) h) (phase_lower _ _ _ l)

theorem stretch (q : Seq) (h : ∀ n, 0 ≤ q n ∧ q n ≤ 1) (d : ℕ) :
    Stretch q (q ∘ phase d) (walls d) d where
  values := h
  stream := fun _ => h _
  long := wall_growth d
  cost := wall_cost d
  flatOn := by intro j n l b; rw [Function.comp_apply,phase_exact d j n l b]
  tail := fun k => (eventually_ge_atTop (walls d k)).mono fun n hn =>
    ⟨phase d n,phase_lower _ _ _ hn,rfl⟩

end DensitySpectrum

#print axioms DensitySpectrum.wall_inc
#print axioms DensitySpectrum.wall_growth
#print axioms DensitySpectrum.wall_cost
#print axioms DensitySpectrum.reaches
#print axioms DensitySpectrum.phase_end
#print axioms DensitySpectrum.phase_lower
#print axioms DensitySpectrum.phase_exact
#print axioms DensitySpectrum.stretch
