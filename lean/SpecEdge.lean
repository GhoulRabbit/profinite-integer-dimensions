import SpecSmooth
import SpecChange
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

theorem edge_zero (d : ℕ) : Tendsto (edge d) atTop (𝓝 0) := by
  unfold edge
  apply tendsto_const_nhds.div_atTop
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (a+d))] with n hn
  change a + d ≤ (n:ℝ) at hn
  exact le_sub_iff_add_le.mpr hn

theorem layer_unit {f : Seq} (d : ℕ) (h : ∀ n, 0 ≤ f n ∧ f n ≤ 1) : unit (layer f d) := by
  filter_upwards [eventually_gt_atTop d] with n h'
  have a := vol_pos (d+1) n h'
  exact ⟨div_nonneg (fold_nonneg (fun i => (h i).1) _ _) a.le,
    (div_le_one a).mpr (fold_mono (g:=flat) (fun i => (h i).2) _ _)⟩

variable (f : Seq) (c E : ℝ)

theorem layer_low (d : ℕ) (h : ∀ n, c*n - E ≤ total f n) :
    ∀ᶠ n in atTop, c - E * edge d n ≤ layer f d n := by
  filter_upwards [eventually_gt_atTop d] with n hn
  have r := smooth_lo f c E n (fun m _ => h m) d n le_rfl
  have p := vol_pos (d+1) n hn
  unfold layer
  rw [← edge_ratio d n hn, ← mul_div_assoc, sub_div' p.ne']
  rw [div_le_div_iff_of_pos_right p]
  linarith

theorem layer_high (d : ℕ) (h : ∀ n, total f n ≤ c*n + E) :
    ∀ᶠ n in atTop, layer f d n ≤ c + E * edge d n := by
  filter_upwards [eventually_gt_atTop d] with n hn
  have r := smooth_hi f c E n (fun m _ => h m) d n le_rfl
  have p := vol_pos (d+1) n hn
  unfold layer
  rw [← edge_ratio d n hn, ← mul_div_assoc, div_le_iff₀ p, add_mul,div_mul_cancel₀ _ p.ne']
  exact r

theorem block_fit (d : ℕ) (q : Seq) (N : ℕ → ℕ) (B : Seq)
    (large : Tendsto N atTop atTop)
    (cost : Tendsto (fun j => B j * edge d (N j)) atTop (𝓝 0))
    (pref : ∀ j, ∀ m ≤ N j, |total f m - q j*m| ≤ B j) :
    Tendsto (fun j => layer f d (N j) - q j) atTop (𝓝 0) := by
  apply vanishing cost
  filter_upwards [large.eventually (eventually_gt_atTop d)] with j hj
  exact charge f _ _ _ (pref j) d hj

end DensitySpectrum

#print axioms DensitySpectrum.edge_zero
#print axioms DensitySpectrum.layer_unit
#print axioms DensitySpectrum.layer_low
#print axioms DensitySpectrum.layer_high
#print axioms DensitySpectrum.block_fit
