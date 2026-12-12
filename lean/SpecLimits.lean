import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

abbrev Seq := ℕ → ℝ

def unit (x : Seq) := ∀ᶠ n in atTop, 0 ≤ x n ∧ x n ≤ 1

variable {x y : Seq}

theorem bounds (h : unit x) :
    IsBoundedUnder (· ≥ ·) atTop x ∧ IsBoundedUnder (· ≤ ·) atTop x :=
  ⟨isBoundedUnder_of_eventually_ge (h.mono fun _ t => t.1),
   isBoundedUnder_of_eventually_le (h.mono fun _ t => t.2)⟩

theorem pass_upper (hx : unit x) (hy : unit y)
    (e : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    limsup x atTop ≤ limsup y atTop := by
  by_contra! h
  obtain ⟨a,ha,hb⟩ := exists_between h
  have u := frequently_lt_of_lt_limsup (bounds hx).1.isCoboundedUnder_le hb
  obtain ⟨b,hc,hd⟩ := exists_between ha
  have v := eventually_lt_of_limsup_lt hc (bounds hy).2
  have r := e.eventually (gt_mem_nhds (sub_pos.mpr hd))
  obtain ⟨n,l,m,p⟩ := (u.and_eventually (v.and r)).exists
  change x n - y n < a-b at p
  linarith

theorem pass_lower (hx : unit x) (hy : unit y)
    (e : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    liminf x atTop ≤ liminf y atTop := by
  by_contra! h
  obtain ⟨a,ha,hb⟩ := exists_between h
  have u := frequently_lt_of_liminf_lt (bounds hy).2.isCoboundedUnder_ge ha
  obtain ⟨b,hc,hd⟩ := exists_between hb
  have v := eventually_lt_of_lt_liminf hd (bounds hx).1
  have r := e.eventually (gt_mem_nhds (sub_pos.mpr hc))
  obtain ⟨n,l,m,p⟩ := (u.and_eventually (v.and r)).exists
  change x n - y n < b-a at p
  linarith

theorem same_ends (hx : unit x) (hy : unit y)
    (e : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    liminf x atTop = liminf y atTop ∧ limsup x atTop = limsup y atTop := by
  have r : Tendsto (fun n => y n - x n) atTop (𝓝 0) := by
    simpa only [neg_zero, neg_sub] using e.neg
  exact ⟨le_antisymm (pass_lower hx hy e) (pass_lower hy hx r),
         le_antisymm (pass_upper hx hy e) (pass_upper hy hx r)⟩

end DensitySpectrum

#print axioms DensitySpectrum.bounds
#print axioms DensitySpectrum.pass_upper
#print axioms DensitySpectrum.pass_lower
#print axioms DensitySpectrum.same_ends
