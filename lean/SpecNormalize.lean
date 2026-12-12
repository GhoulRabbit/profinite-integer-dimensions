import SpecStretch
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum
def share (f : Seq) (d : ℕ) : Seq := fun n => layer f d n / layer parity d n

theorem half_ends {x : Seq} (h : unit x) :
    liminf (half x) atTop = liminf x atTop / 2 ∧
    limsup (half x) atTop = limsup x atTop / 2 := by
  have i : Monotone (fun t : ℝ => t/2) := fun _ _ e =>
    div_le_div_of_nonneg_right e (by norm_num)
  have v : Continuous (fun t : ℝ => t/2) := continuous_id.div_const _
  exact ⟨(i.map_liminf_of_continuousAt x v.continuousAt
    (bounds h).2.isCoboundedUnder_ge (bounds h).1).symm,
    (i.map_limsup_of_continuousAt x v.continuousAt
    (bounds h).2 (bounds h).1.isCoboundedUnder_le).symm⟩

theorem half_eventual {x : Seq} (h : unit x) : unit (half x) := by
  filter_upwards [h] with n hn
  unfold half
  constructor <;> linarith [hn.1,hn.2]

theorem parity_pos (d : ℕ) : ∀ᶠ n in atTop, 0 < layer parity d n :=
  (even_mass d).eventually (lt_mem_nhds (by norm_num))

theorem share_unit {f : Seq} (d : ℕ) (h : ∀ n, 0 ≤ f n ∧ f n ≤ parity n) :
    unit (share f d) := by
  filter_upwards [parity_pos d] with n hn
  refine ⟨div_nonneg (div_nonneg (fold_nonneg (fun i => (h i).1) _ _) (vol_nonneg _ _)) hn.le,
    (div_le_one hn).2 ?_⟩
  exact div_le_div_of_nonneg_right (fold_mono (fun i => (h i).2) _ _) (vol_nonneg _ _)

theorem share_error {f : Seq} (d : ℕ) (h : ∀ n, 0 ≤ f n ∧ f n ≤ parity n) :
    Tendsto (fun n => half (share f d) n - layer f d n) atTop (𝓝 0) := by
  have t : Tendsto (fun n => |1/2 - layer parity d n|) atTop (𝓝 0) := by
    simpa using ((even_mass d).const_sub (1/2:ℝ)).abs
  apply vanishing t
  filter_upwards [parity_pos d,share_unit d h] with n hn hq
  have r : share f d n * layer parity d n = layer f d n := div_mul_cancel₀ _ hn.ne'
  have a : half (share f d) n - layer f d n = share f d n * (1/2 - layer parity d n) := by
    rw [mul_sub,r,half]
    ring
  rw [a,abs_mul,abs_of_nonneg hq.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hq.2

end DensitySpectrum

#print axioms DensitySpectrum.half_ends
#print axioms DensitySpectrum.half_eventual
#print axioms DensitySpectrum.parity_pos
#print axioms DensitySpectrum.share_unit
#print axioms DensitySpectrum.share_error
