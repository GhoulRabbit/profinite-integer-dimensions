import SpecEdge
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

/-- Prefix bounds at every interior slope, plus a discrepancy estimate
at the ends of the long blocks. No convergence of the row is assumed. -/
structure Blocks (f q : Seq) (N : ℕ → ℕ) (B : Seq) (d : ℕ) : Prop where
  bits : ∀ n, 0 ≤ f n ∧ f n ≤ 1
  goals : unit q
  long : Tendsto N atTop atTop
  cost : Tendsto (fun j => B j * edge d (N j)) atTop (𝓝 0)
  pref : ∀ j, ∀ m ≤ N j, |total f m - q j*m| ≤ B j
  low : ∀ c < liminf q atTop, ∃ E, ∀ m, c*m - E ≤ total f m
  high : ∀ c > limsup q atTop, ∃ E, ∀ m, total f m ≤ c*m + E

variable {f q : Seq} {N : ℕ → ℕ} {B : Seq} {d : ℕ}

theorem lower_bound (a : Blocks f q N B d) :
    liminf q atTop ≤ liminf (layer f d) atTop := by
  by_contra! h
  obtain ⟨c,hc,u⟩ := exists_between h
  obtain ⟨E,e⟩ := a.low c u
  have l : Tendsto (fun n => c - E * edge d n) atTop (𝓝 c) := by
    simpa only [mul_zero,sub_zero] using
      (tendsto_const_nhds (x:=c)).sub ((tendsto_const_nhds (x:=E)).mul (edge_zero d))
  obtain ⟨b,v,w⟩ := exists_between hc
  have t := (l.eventually (lt_mem_nhds w)).and (layer_low f c E d e)
  apply not_le_of_gt v
  exact le_liminf_of_le (bounds (layer_unit d a.bits)).2.isCoboundedUnder_ge
    (t.mono fun _ g => le_trans (le_of_lt g.1) g.2)

theorem upper_bound (a : Blocks f q N B d) :
    limsup (layer f d) atTop ≤ limsup q atTop := by
  by_contra! h
  obtain ⟨c,u,hc⟩ := exists_between h
  obtain ⟨E,e⟩ := a.high c u
  have l : Tendsto (fun n => c + E * edge d n) atTop (𝓝 c) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x:=c)).add ((tendsto_const_nhds (x:=E)).mul (edge_zero d))
  obtain ⟨b,v,w⟩ := exists_between hc
  have t := (l.eventually (gt_mem_nhds v)).and (layer_high f c E d e)
  apply not_le_of_gt w
  exact limsup_le_of_le (bounds (layer_unit d a.bits)).1.isCoboundedUnder_le
    (t.mono fun _ g => le_trans g.2 (le_of_lt g.1))

theorem along {x : Seq} (a : unit x) (l : Tendsto N atTop atTop) :
    liminf x atTop ≤ liminf (x ∘ N) atTop ∧ limsup (x ∘ N) atTop ≤ limsup x atTop := by
  have e : unit (x ∘ N) := l.eventually a
  constructor
  · by_contra! h
    obtain ⟨b,u,v⟩ := exists_between h
    exact not_le_of_gt u (le_liminf_of_le (bounds e).2.isCoboundedUnder_ge
      ((l.eventually (eventually_lt_of_lt_liminf v (bounds a).1)).mono fun _ w => le_of_lt w))
  · by_contra! h
    obtain ⟨b,u,v⟩ := exists_between h
    exact not_le_of_gt v (limsup_le_of_le (bounds e).1.isCoboundedUnder_le
      ((l.eventually (eventually_lt_of_limsup_lt u (bounds a).2)).mono fun _ w => le_of_lt w))

theorem smooth_ends (a : Blocks f q N B d) :
    liminf (layer f d) atTop = liminf q atTop ∧
    limsup (layer f d) atTop = limsup q atTop := by
  have e := layer_unit d a.bits
  have k : unit (layer f d ∘ N) := a.long.eventually e
  obtain ⟨i,j⟩ := same_ends k a.goals (block_fit f d q N B a.long a.cost a.pref)
  obtain ⟨u,v⟩ := along e a.long
  rw [i] at u
  rw [j] at v
  exact ⟨le_antisymm u (lower_bound a),le_antisymm (upper_bound a) v⟩

end DensitySpectrum

#print axioms DensitySpectrum.lower_bound
#print axioms DensitySpectrum.upper_bound
#print axioms DensitySpectrum.along
#print axioms DensitySpectrum.smooth_ends
