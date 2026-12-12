import SpecNormalize
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum
/-- A finite comparison that also covers zero selected coordinates. -/
theorem index_error (A B F T E V : ℝ) (hv : 0 < V) (ht : V/4 ≤ T)
    (hf : 0 ≤ F) (hu : F ≤ T) (ha : F ≤ A) (ha' : A ≤ F+E)
    (hb : T ≤ B) (hb' : B ≤ T+E) :
    |A/B - F/T| ≤ 4*E/V := by
  have t : 0 < T := by linarith
  have b := t.trans_le hb
  have u := (div_le_one t).2 hu
  have w := div_nonneg hf t.le
  have j : F/T*T = F := div_mul_cancel₀ _ t.ne'
  have g : 0 ≤ F/T*(B-T) := mul_nonneg w (sub_nonneg.2 hb)
  have l := mul_le_of_le_one_left (sub_nonneg.2 hb) u
  have a : |A-F/T*B| ≤ E := by
    rw [mul_sub] at g l
    rw [abs_le]
    constructor <;> linarith
  rw [div_sub' b.ne',abs_div,abs_of_pos b,mul_comm B (F/T)]
  refine (div_le_div_of_nonneg_right a b.le).trans ?_
  rw [div_le_div_iff₀ b hv]
  have p := mul_le_mul_of_nonneg_left (show V ≤ 4*B by linarith) (show 0 ≤ E by linarith)
  linarith

structure IndexBounds (f : Seq) (d : ℕ) (A B : Seq) : Prop where
  within : ∀ᶠ n in atTop, 0 ≤ A n ∧ A n ≤ B n
  control : ∃ C : ℝ, ∀ᶠ n in atTop,
    foldSum f (d+1) n ≤ A n ∧ A n ≤ foldSum f (d+1) n + C * vol d n ∧
    foldSum parity (d+1) n ≤ B n ∧ B n ≤ foldSum parity (d+1) n + C * vol d n

theorem index_limit {f A B : Seq} (d : ℕ) (p : ∀ n, 0 ≤ f n ∧ f n ≤ parity n)
    (b : IndexBounds f d A B) :
    Tendsto (fun n => A n / B n - share f d n) atTop (𝓝 0) := by
  obtain ⟨C,e⟩ := b.control
  have t : Tendsto (fun n => 4*C * edge d n) atTop (𝓝 0) := by
    simpa using (edge_zero d).const_mul (4*C)
  have v : ∀ᶠ n in atTop, (1/4:ℝ) < layer parity d n :=
    (even_mass d).eventually (lt_mem_nhds (by norm_num))
  apply vanishing t
  filter_upwards [e,v,eventually_gt_atTop d] with n h hn hdn
  have g := vol_pos (d+1) n hdn
  have r := (lt_div_iff₀ g).1 hn
  have x := index_error (A n) (B n) _ _ _ _ g (by linarith : vol (d+1) n / 4 ≤ foldSum parity (d+1) n)
    (fold_nonneg (fun i => (p i).1) _ _) (fold_mono (fun i => (p i).2) _ _)
    h.1 h.2.1 h.2.2.1 h.2.2.2
  unfold share layer
  rw [div_div_div_cancel_right₀ g.ne',← edge_ratio d n hdn, ← mul_div_assoc, mul_assoc]
  exact x

end DensitySpectrum

#print axioms DensitySpectrum.index_error
#print axioms DensitySpectrum.index_limit
