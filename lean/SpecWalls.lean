import SpecCarry
import SpecEndpoints
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

def half (q : Seq) : Seq := fun n => q n / 2

structure Stretch (q r : Seq) (N : ℕ → ℕ) (d : ℕ) : Prop where
  values : ∀ n, 0 ≤ q n ∧ q n ≤ 1
  stream : ∀ n, 0 ≤ r n ∧ r n ≤ 1
  long : Tendsto N atTop atTop
  cost : Tendsto (fun j => (N j + 2 : ℝ) * edge d (N (j+1))) atTop (𝓝 0)
  flatOn : ∀ j n, N j ≤ n → n < N (j+1) → r n = q j
  tail : ∀ k, ∀ᶠ n in atTop, ∃ j ≥ k, r n = q j

variable {q r : Seq} {N : ℕ → ℕ} {d : ℕ}

theorem half_unit (h : ∀ n, 0 ≤ q n ∧ q n ≤ 1) : unit (half q) := by
  refine Eventually.of_forall fun n => ?_
  unfold half
  constructor <;> linarith [(h n).1,(h n).2]

theorem stream_tail (a : Stretch q r N d) (P : ℝ → Prop)
    (h : ∀ᶠ j in atTop, P (q j)) : ∀ᶠ n in atTop, P (r n) := by
  obtain ⟨j,e⟩ := eventually_atTop.1 h
  filter_upwards [a.tail j] with n hn
  obtain ⟨i,b,g⟩ := hn
  rw [g]; exact e i b

theorem low_slope (a : Stretch q r N d) (c : ℝ) (hc : c < liminf (half q) atTop) :
    ∃ E, ∀ m, c*m - E ≤ total (picks r) m := by
  have v := eventually_lt_of_lt_liminf hc (bounds (half_unit a.values)).1
  have y := stream_tail a (fun x => c < x / 2) v
  obtain ⟨n,h⟩ := eventually_atTop.1 y
  by_cases b : 0 ≤ c
  · have u : 2*c ≤ 1 := by linarith [h n le_rfl,(a.stream n).2]
    refine ⟨n+2,fun m => ?_⟩
    have t := carry_lo a.stream (2*c) (by linarith) u n m
      fun i e _ => by linarith [h i e]
    linarith
  · refine ⟨0,fun m => ?_⟩
    have z : total (picks r) m ≥ 0 := Finset.sum_nonneg fun i _ => by
      rcases pick_binary a.stream i with e|e <;> simp [e]
    exact (sub_zero _).le.trans ((mul_nonpos_of_nonpos_of_nonneg (not_le.1 b).le
      (Nat.cast_nonneg m)).trans z)

theorem high_slope (a : Stretch q r N d) (c : ℝ) (hc : limsup (half q) atTop < c) :
    ∃ E, ∀ m, total (picks r) m ≤ c*m + E := by
  have v := eventually_lt_of_limsup_lt hc (bounds (half_unit a.values)).2
  have y := stream_tail a (fun x => x/2 < c) v
  obtain ⟨n,h⟩ := eventually_atTop.1 y
  have b : 0 ≤ 2*c := by linarith [h n le_rfl,(a.stream n).1]
  refine ⟨n+2,fun m => ?_⟩
  let u := min (2*c) 1
  have r₁ : 0 ≤ u := le_min b zero_le_one
  have r₂ : u ≤ (1:ℝ) := min_le_right _ _
  have r₃ : u ≤ 2*c := min_le_left _ _
  have r₄ : u * m ≤ (2*c) * m := mul_le_mul_of_nonneg_right r₃ (Nat.cast_nonneg _)
  have t := carry_hi a.stream u r₁ r₂ n m
    fun i e _ => le_min (by linarith [h i e]) (a.stream i).2
  linarith

theorem stretch_blocks (a : Stretch q r N d) :
    Blocks (picks r) (half q) (fun j => N (j+1)) (fun j => (N j : ℝ)+2) d where
  bits := fun n => by rcases pick_binary a.stream n with e|e <;> simp [e]
  goals := half_unit a.values
  long := a.long.comp (tendsto_add_atTop_nat 1)
  cost := a.cost
  pref := fun j m h => carry_block a.stream _ (a.values j).1 (a.values j).2 (N j) m
    fun i b e => a.flatOn _ _ b (e.trans_le h)
  low := low_slope a
  high := high_slope a

end DensitySpectrum

#print axioms DensitySpectrum.half_unit
#print axioms DensitySpectrum.stream_tail
#print axioms DensitySpectrum.low_slope
#print axioms DensitySpectrum.high_slope
#print axioms DensitySpectrum.stretch_blocks
