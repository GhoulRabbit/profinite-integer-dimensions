import SpecCompare
import SpecChange
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

/-- Only the two classical asymptotics at the bottom depend on prime distribution. -/
structure PrimeScales (π : ℕ → ℕ) (M ψ w : Seq) : Prop where
  growth : Tendsto π atTop atTop
  hit : ∀ᶠ k in atTop, ∃ n, π n = k
  positive : ∀ᶠ n in atTop, 0 < ψ n
  upper : ∀ᶠ n in atTop, ∀ i < π n, w i ≤ M n
  theta : Tendsto (fun n => total w (π n) / ψ n) atTop (𝓝 1)
  pnt : Tendsto (fun n => π n * M n / ψ n) atTop (𝓝 1)

structure ImageScales (π : ℕ → ℕ) (ψ w r H : Seq) : Prop where
  rank : ∀ i, 0 ≤ r i ∧ r i ≤ 1
  bounds : ∀ᶠ n in atTop, 0 ≤ H n ∧ H n ≤ ψ n
  first : ∀ᶠ n in atTop, marked r w (π n) ≤ H n
  higher : ∀ᶠ n in atTop, H n - marked r w (π n) ≤ ψ n - total w (π n)

variable {π : ℕ → ℕ} {M ψ w r H : Seq}

/-- Uniform error before taking either extremal limit. -/
theorem uniform_error (p : PrimeScales π M ψ w) :
    ∃ e : Seq, Tendsto e atTop (𝓝 0) ∧
    ∀ r H : Seq, ImageScales π ψ w r H →
      ∀ᶠ n in atTop, |H n / ψ n - mean r (π n)| ≤ e n := by
  have t := ((tendsto_const_nhds (x:=(1:ℝ))).sub p.theta).add (p.pnt.sub p.theta)
  have u := t.add (p.pnt.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs
  simp only [sub_self,zero_add,abs_zero] at u
  refine ⟨_,u,?_⟩
  intro r H a
  filter_upwards [p.growth.eventually (eventually_gt_atTop 0),p.positive,p.upper,a.first,a.higher]
    with n hk hp hm l d
  exact rank_estimate r w (π n) (M n) (ψ n) (H n) hk hp a.rank hm l d

theorem prime_rank_formula (p : PrimeScales π M ψ w) (a : ImageScales π ψ w r H) :
    liminf (fun n => H n / ψ n) atTop = liminf (mean r) atTop ∧
    limsup (fun n => H n / ψ n) atTop = limsup (mean r) atTop := by
  obtain ⟨_,t,e⟩ := uniform_error p
  have b : unit (fun n => H n / ψ n) := by
    filter_upwards [p.positive, a.bounds] with n h q
    exact ⟨div_nonneg q.1 h.le,(div_le_one h).2 q.2⟩
  have c : unit (mean r ∘ π) := Eventually.of_forall fun n => mean_unit r _ a.rank
  obtain ⟨i,j⟩ := same_ends b c (vanishing t (e r H a))
  obtain ⟨k,l⟩ := repeats (mean r) π p.growth p.hit
  exact ⟨i.trans k,j.trans l⟩

end DensitySpectrum

#print axioms DensitySpectrum.uniform_error
#print axioms DensitySpectrum.prime_rank_formula
