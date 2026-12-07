import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

open Set
namespace OSP.ERDOS_POMERANCE

def Rect (f : ℝ → ℝ) : Prop :=
  ∀ r y z : ℝ, 1 ≤ r → r ≤ y → y ≤ z →
    f y + r * f (z/r) ≥ r * f (y/r) + f z

theorem midpoint_geometric {f : ℝ → ℝ} (h : Rect f) {r y : ℝ}
    (hr : 1 ≤ r) (hy : r ≤ y) :
    r * f (y/r) + f (y*r) ≤ (r+1)*f y := by
  have hr0 : 0 < r := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hyy : y ≤ y*r := by nlinarith
  have hh := h r y (y*r) hr hy hyy
  rw [mul_div_cancel_right₀ _ hr0.ne'] at hh
  linarith

theorem concave_of_rect {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 1))
    (hrect : Rect f) : ConcaveOn ℝ (Ici 1) f := by
  apply concaveOn_iff_slope_anti_adjacent.mpr
  refine ⟨convex_Ici 1, ?_⟩
  intro a y b ha hb hay hyb
  let s := (f b - f a)/(b-a)
  let g := fun t : ℝ => f t - (f a + (t-a)*s)
  have hs : (b-a)*s = f b-f a := by
    dsimp [s]
    field_simp [show b-a ≠ 0 by linarith]
  have hga : g a = 0 := by simp [g]
  have hgb : g b = 0 := by dsimp [g]; linarith
  have hcont : ContinuousOn g (Icc a b) := by
    refine (hc.mono ?_).sub (continuousOn_const.add
      ((continuous_id.continuousOn.sub continuousOn_const).mul continuousOn_const))
    intro t ht
    exact le_trans ha ht.1
  by_contra hbad
  have hfpos : (f y - f a)/(y-a) < (f b - f y)/(b-y) := lt_of_not_ge hbad
  have hcross := (div_lt_div_iff₀ (by linarith : 0 < y-a)
      (by linarith : 0 < b-y)).mp hfpos
  have hgy : g y < 0 := by
    dsimp [g]
    have hd : 0 < b-a := by linarith
    have he : 0 ≤ (b-a)*(f a+(y-a)*s-f y) := by
      have hEq : (b-a)*((y-a)*s)=(y-a)*(f b-f a) := by
        calc
          (b-a)*((y-a)*s)=(y-a)*((b-a)*s) := by ring
          _ = _ := by rw [hs]
      nlinarith
    have hEq : (b-a)*((y-a)*s)=(y-a)*(f b-f a) := by
      calc
        (b-a)*((y-a)*s)=(y-a)*((b-a)*s) := by ring
        _ = _ := by rw [hs]
    by_contra! hh
    have hh' := mul_nonneg hd.le hh
    nlinarith only [hcross,hEq,hh']
  obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) hcont
  have hgm : g p < 0 := lt_of_le_of_lt (hmin ⟨hay.le,hyb.le⟩) hgy
  let W := Icc a b ∩ {x : ℝ | g x = g p}
  have hW : IsCompact W := by
    apply isCompact_Icc.of_isClosed_subset
    · exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    · exact inter_subset_left
  obtain ⟨q,hqmem,hqmin⟩ := hW.exists_isLeast ⟨p,hp,rfl⟩
  have hq : q ∈ Icc a b := hqmem.1
  have hgq : g q = g p := hqmem.2
  have haq : a < q := by
    rcases hq.1.eq_or_lt with he | he
    · rw [← he,hga] at hgq
      linarith
    · exact he
  have hqb : q < b := by
    rcases hq.2.eq_or_lt with he | he
    · rw [he,hgb] at hgq
      linarith
    · exact he
  have ha0 : 0 < a := by linarith [show 1 ≤ a from ha]
  have hq0 : 0 < q := by linarith
  let r := min ((q/a+1)/2) ((b/q+1)/2)
  have hr : 1 < r := by
    apply lt_min
    · have hh : 1 < q/a := (lt_div_iff₀ ha0).mpr (by linarith)
      linarith
    · have hh : 1 < b/q := (lt_div_iff₀ hq0).mpr (by linarith)
      linarith
  have hr0 : 0 < r := by linarith
  have hleft : a ≤ q/r := by
    apply (le_div_iff₀ hr0).mpr
    have hh : r ≤ q/a := by
      have hh0 : 1 < q/a := (lt_div_iff₀ ha0).mpr (by linarith)
      have hh1 : r ≤ (q/a+1)/2 := min_le_left _ _
      linarith
    have := (le_div_iff₀ ha0).mp hh
    linarith
  have hright : q*r ≤ b := by
    have hh : r ≤ b/q := by
      have hh0 : 1 < b/q := (lt_div_iff₀ hq0).mpr (by linarith)
      have hh1 : r ≤ (b/q+1)/2 := min_le_right _ _
      linarith
    have := (le_div_iff₀ hq0).mp hh
    linarith
  have hlu : q/r < q := (div_lt_iff₀ hr0).mpr (by nlinarith)
  have hrv : q ≤ q*r := by nlinarith
  have hrq : r ≤ q := by
    have hh : 1 ≤ q/r := le_trans ha hleft
    have := (le_div_iff₀ hr0).mp hh
    linarith
  have hM := midpoint_geometric hrect hr.le hrq
  have he : r*(q/r)=q := by field_simp
  have hgM : r*g (q/r)+g (q*r) ≤ (r+1)*g q := by
    dsimp [g]
    calc
      _ = r*f (q/r) + f (q*r) - (r+1)*(f a+(q-a)*s) := by
         linear_combination -s*he
      _ ≤ _ := by nlinarith
  have h1 := hmin (show q/r ∈ Icc a b from ⟨hleft, hlu.le.trans hq.2⟩)
  have h2 := hmin (show q*r ∈ Icc a b from ⟨hq.1.trans hrv,hright⟩)
  have heq : g (q/r)=g p := by
    apply le_antisymm _ h1
    by_contra! hh
    have hp := mul_pos hr0 (sub_pos.mpr hh)
    rw [hgq] at hgM
    have h2' : g p ≤ g (q*r) := h2
    nlinarith only [h2',hgM,hp]
  have hsuch : q/r ∈ W := ⟨⟨hleft,hlu.le.trans hq.2⟩,heq⟩
  exact (not_le_of_gt hlu) (hqmin hsuch)

end OSP.ERDOS_POMERANCE
open Set Filter
open scoped Topology
namespace OSP.ERDOS_POMERANCE

noncomputable def proportion (f : ℝ → ℝ) (c : ℝ) : ℝ := f c/(c-1)

theorem strict_ratio {f : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ici 1) f) (h1 : f 1 = 0)
    (hbelow : ∀ c > 1, proportion f c < 1)
    (hnear : Tendsto (proportion f) (𝓝[>] (1:ℝ)) (𝓝 1)) :
    StrictAntiOn (proportion f) (Ioi 1) := by
  have hs := (concaveOn_iff_slope_anti_adjacent.mp hc).2
  intro x hx y hy hxy
  have hx' : 1 < x := hx
  have hy' : 1 < y := hy
  have hnon := hs (show (1:ℝ)∈Ici 1 by simp) hy'.le hx' hxy
  rw [h1,sub_zero] at hnon
  have hle : proportion f y ≤ proportion f x := by
    unfold proportion
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hh := (div_le_div_iff₀ (show 0 < y-x by linarith) (show 0 < x-1 by linarith)).mp hnon
    nlinarith
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hys : f y = (y-1)*proportion f x := by
    rw [← heq]
    unfold proportion
    field_simp [show y-1 ≠ 0 by linarith]
  have hxs : f x = (x-1)*proportion f x := by
    unfold proportion
    field_simp [show x-1 ≠ 0 by linarith]
  have hb : ∀ z ∈ Ioo (1:ℝ) x, proportion f z ≤ proportion f x := by
    intro z hz
    have hh := hs (show z∈Ici 1 from hz.1.le) hy'.le hz.2 hxy
    have hh' := (div_le_div_iff₀ (by linarith : 0 < y-x) (by linarith [hz.2] : 0 < x-z)).mp hh
    rw [hys,hxs] at hh'
    have hg : f z ≤ (z-1)*proportion f x := by
      by_contra! hcontra
      have hpos := mul_pos (show 0 < y-x by linarith)
        (sub_pos.mpr hcontra)
      nlinarith only [hh',hpos]
    unfold proportion at ⊢
    apply (div_le_iff₀ (by linarith [hz.1])).mpr
    simpa [mul_comm,proportion] using hg
  have hev : ∀ᶠ z in 𝓝[>] (1:ℝ), proportion f z ≤ proportion f x := by
    have hleft : Ioi (1:ℝ) ∈ 𝓝[>] (1:ℝ) := self_mem_nhdsWithin
    have hright : Iio x ∈ 𝓝[>] (1:ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx')
    filter_upwards [hleft,hright] with z hz hz'
    exact hb z ⟨hz,hz'⟩
  have := le_of_tendsto hnear hev
  linarith [hbelow x hx']

end OSP.ERDOS_POMERANCE

open scoped Classical
namespace OSP.ERDOS_POMERANCE

def Matchable (s : Finset ℕ) : Prop :=
  ∃ a : ℕ → ℕ, Set.InjOn a (↑s : Set ℕ) ∧
    ∀ m ∈ s, 1 < a m ∧ a m < m ∧ a m ∣ m

def Augmentation : Prop :=
  ∀ I J : Finset ℕ, Matchable I → Matchable J → I.card < J.card →
    ∃ e ∈ J, e ∉ I ∧ Matchable (insert e I)

theorem Matchable.mono {s t : Finset ℕ} (h : Matchable t) (hst : s ⊆ t) : Matchable s := by
  obtain ⟨a,ha,hd⟩ := h
  exact ⟨a,ha.mono (by intro x hx; exact hst hx),fun m hm => hd m (hst hm)⟩

theorem matchable_empty : Matchable ∅ := by
  refine ⟨fun _ => 0,?_ ,?_⟩ <;> simp [Set.InjOn]

noncomputable def rank (s : Finset ℕ) : ℕ :=
  (s.powerset.filter Matchable).sup Finset.card

theorem rank_realized (s : Finset ℕ) :
    ∃ t ⊆ s, Matchable t ∧ t.card = rank s := by
  have hne : (s.powerset.filter Matchable).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),matchable_empty⟩⟩
  obtain ⟨t,ht,hr⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨t,Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1,
    (Finset.mem_filter.mp ht).2,hr.symm⟩

theorem card_le_rank {s t : Finset ℕ} (h : t ⊆ s) (ht : Matchable t) : t.card ≤ rank s :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h,ht⟩)

theorem rank_mono {s t : Finset ℕ} (h : s ⊆ t) : rank s ≤ rank t := by
  obtain ⟨a,ha,hm,he⟩ := rank_realized s
  exact he ▸ card_le_rank (ha.trans h) hm

theorem rank_le (s : Finset ℕ) : rank s ≤ s.card := by
  obtain ⟨a,ha,hm,he⟩ := rank_realized s
  exact he ▸ Finset.card_le_card ha

theorem rank_change {s t : Finset ℕ} (h : s ⊆ t) : rank t ≤ rank s+(t\s).card := by
  obtain ⟨a,hat,ha,he⟩ := rank_realized t
  have h1 := card_le_rank (Finset.inter_subset_right (s₁ := a) (s₂ := s))
    (ha.mono Finset.inter_subset_left)
  have h2 : (a\s).card ≤ (t\s).card :=
    Finset.card_le_card (by
      intro x hx
      obtain ⟨ha,hs⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hat ha,hs⟩)
  have h3 := Finset.card_sdiff_add_card_inter a s
  omega

theorem extend_rank (hAug : Augmentation) {I S : Finset ℕ}
    (hIS : I ⊆ S) (hI : Matchable I) :
    ∃ J, I ⊆ J ∧ J ⊆ S ∧ Matchable J ∧ J.card = rank S := by
  induction hn : rank S-I.card using Nat.strongRecOn generalizing I with
  | ind n ih =>
    have hcard := card_le_rank hIS hI
    by_cases hz : n = 0
    · exact ⟨I,Finset.Subset.refl _,hIS,hI,by omega⟩
    · obtain ⟨J,hJS,hJ,he⟩ := rank_realized S
      obtain ⟨e,heJ,heI,heM⟩ := hAug I J hI hJ (by omega)
      have hES := Finset.insert_subset (hJS heJ) hIS
      have hlt : rank S-(insert e I).card < n := by
        rw [Finset.card_insert_of_notMem heI]
        omega
      obtain ⟨B,hIB,hBS,hB,hBr⟩ := ih _ hlt hES heM rfl
      exact ⟨B,(Finset.subset_insert e I).trans hIB,hBS,hB,hBr⟩

theorem rank_submodular (aug : Augmentation) (S T : Finset ℕ) :
    rank (S∪T)+rank (S∩T) ≤ rank S+rank T := by
  obtain ⟨I,hI,hmI,hi⟩ := rank_realized (S∩T)
  obtain ⟨J,hIJ,hJ,hmJ,hj⟩ := extend_rank aug (hI.trans Finset.inter_subset_left) hmI
  obtain ⟨K,hJK,hK,hmK,hk⟩ := extend_rank aug (hJ.trans Finset.subset_union_left) hmJ
  have he : K∩S=J := by
    have hS : K∩S ⊆ S := Finset.inter_subset_right
    have hc := card_le_rank hS (hmK.mono Finset.inter_subset_left)
    have hsub : J ⊆ K∩S := fun a ha => Finset.mem_inter.mpr ⟨hJK ha,hJ ha⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsub' : I ∪ (K\J) ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.inter_subset_right (hI hx)
    · obtain ⟨hxK,hxJ⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp (hK hxK) with hxS | hxT
      · exact False.elim (hxJ (he ▸ Finset.mem_inter.mpr ⟨hxK,hxS⟩))
      · exact hxT
  have hIK : I ∪ (K\J) ⊆ K := by
    intro x hx
    rcases Finset.mem_union.mp hx with hi' | hk'
    · exact hJK (hIJ hi')
    · exact (Finset.mem_sdiff.mp hk').1
  have hdis : Disjoint I (K\J) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (hIJ hx)
  have hU := card_le_rank hsub' (hmK.mono hIK)
  rw [Finset.card_union_of_disjoint hdis] at hU
  have hdiff := Finset.card_sdiff_add_card_eq_card hJK
  omega

end OSP.ERDOS_POMERANCE

open Set Filter
open scoped Topology
namespace OSP.ERDOS_POMERANCE

theorem inverse_root {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 1))
    (hs : StrictAntiOn (proportion f) (Ioi 1))
    (h1 : Tendsto (proportion f) (𝓝[>] (1:ℝ)) (𝓝 1))
    (hinf : Tendsto (proportion f) atTop (𝓝 (1/2:ℝ)))
    {α : ℝ} (ha : 1/2 < α) (hb : α < 1) :
    ∃! t : ℝ, 0 < t ∧ proportion f (1+t) = α := by
  have hnear : ∀ᶠ c in 𝓝[>] (1:ℝ), α < proportion f c :=
    h1.eventually (Ioi_mem_nhds hb)
  have hlarge : ∀ᶠ c in atTop, proportion f c < α :=
    hinf.eventually (Iio_mem_nhds ha)
  have he : ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Ioi (1:ℝ) := self_mem_nhdsWithin
  obtain ⟨x,hxp,hx0⟩ := (hnear.and he).exists
  have hx : (1:ℝ) < x := hx0
  obtain ⟨y,hyp,hyx⟩ := (hlarge.and (eventually_gt_atTop x)).exists
  have hy : x < y := hyx
  have hcont : ContinuousOn (proportion f) (Icc x y) := by
    apply ContinuousOn.div (hc.mono (by intro z hz; exact hx.le.trans hz.1))
      (continuous_id.sub continuous_const).continuousOn
    intro z hz
    have hz' : x ≤ z := hz.1
    change z-1 ≠ 0
    linarith
  have hf : α ∈ Icc (proportion f y) (proportion f x) := ⟨hyp.le,hxp.le⟩
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hy.le hcont hf
  have hz' : 1 < z := hx.trans_le hz.1
  refine ⟨z-1, ⟨by linarith, by rwa [show 1+(z-1)=z by ring]⟩, ?_⟩
  intro t ht
  have hst : 1+t∈Ioi (1:ℝ) := by change 1<1+t; linarith [ht.1]
  have hzz : 1+t=z := hs.injOn hst hz' (ht.2.trans he.symm)
  linarith

end OSP.ERDOS_POMERANCE

open Set Filter
open scoped Topology
namespace OSP.ERDOS_POMERANCE

noncomputable def iv (a b : ℝ) : Finset ℕ := Finset.Icc ⌈a⌉₊ ⌊b⌋₊

theorem mem_iv {a b : ℝ} {m : ℕ} (hb : 0 ≤ b) :
    m ∈ iv a b ↔ a ≤ (m:ℝ) ∧ (m:ℝ) ≤ b := by
  simp only [iv,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff hb]

theorem iv_card {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((iv a b).card:ℝ) ≤ b-a+1 := by
  by_cases hh : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1
  · rw [iv,Nat.card_Icc,Nat.cast_sub hh,Nat.cast_add,Nat.cast_one]
    have h1 := Nat.floor_le (ha.trans hab)
    have h2 := Nat.le_ceil a
    linarith
  · rw [iv,Nat.card_Icc, Nat.sub_eq_zero_of_le (by omega)]
    simp
    linarith

theorem interval_discrepancy {a a' b b' : ℝ}
    (ha : 0 ≤ a) (haa : a ≤ a') (hab : a ≤ b) (hbb : b ≤ b') :
    ((rank (iv a b):ℕ):ℝ) - rank (iv a' b') ≤ a'-a+1 ∧
    ((rank (iv a' b'):ℕ):ℝ) - rank (iv a b) ≤ b'-b+1 := by
  have hb := ha.trans hab
  have hb' := hb.trans hbb
  let S := iv a b
  let T := iv a' b'
  have hS : S\T ⊆ iv a a' := by
    intro m hm
    obtain ⟨hmS,hmT⟩ := Finset.mem_sdiff.mp hm
    have h := (mem_iv hb).mp hmS
    have hh : ¬ (a' ≤ (m:ℝ) ∧ (m:ℝ) ≤ b') := fun e => hmT ((mem_iv hb').mpr e)
    exact (mem_iv (ha.trans haa)).mpr ⟨h.1, by have hh' : ¬a' ≤ (m:ℝ) := fun hx => hh ⟨hx,h.2.trans hbb⟩; exact le_of_not_ge hh'⟩
  have hT : T\S ⊆ iv b b' := by
    intro m hm
    obtain ⟨hmT,hmS⟩ := Finset.mem_sdiff.mp hm
    have h := (mem_iv hb').mp hmT
    have hh : ¬ (a ≤ (m:ℝ) ∧ (m:ℝ) ≤ b) := fun e => hmS ((mem_iv hb).mpr e)
    exact (mem_iv hb').mpr ⟨by have hh' : ¬(m:ℝ) ≤ b := fun hx => hh ⟨haa.trans h.1,hx⟩; exact le_of_not_ge hh', h.2⟩
  have leftN : rank S ≤ rank T+(S\T).card := by
    have hu : rank S ≤ rank (S∪T) := rank_mono Finset.subset_union_left
    have hh := rank_change (Finset.subset_union_right (s₁ := S) (s₂ := T))
    have he : (S∪T)\T = S\T := by ext x; simp; tauto
    rw [he] at hh
    exact hu.trans hh
  have rightN : rank T ≤ rank S+(T\S).card := by
    have hu : rank T ≤ rank (T∪S) := rank_mono Finset.subset_union_left
    have hh := rank_change (Finset.subset_union_right (s₁ := T) (s₂ := S))
    have he : (T∪S)\S = T\S := by ext x; simp; tauto
    rw [he] at hh
    exact hu.trans hh
  have hsl : ((S\T).card:ℝ) ≤ (iv a a').card := by exact_mod_cast Finset.card_le_card hS
  have htl : ((T\S).card:ℝ) ≤ (iv b b').card := by exact_mod_cast Finset.card_le_card hT
  have hls : (rank S:ℝ) ≤ rank T+((S\T).card:ℝ) := by exact_mod_cast leftN
  have hlt : (rank T:ℝ) ≤ rank S+((T\S).card:ℝ) := by exact_mod_cast rightN
  exact ⟨by linarith [iv_card ha haa],by linarith [iv_card hb hbb]⟩

theorem interval_rank_rectangle (aug : Augmentation) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    rank (iv b c) + rank (iv a d) ≤ rank (iv a c) + rank (iv b d) := by
  have hc := ha.trans (hab.trans hbc)
  have hd := hc.trans hcd
  have hInter : iv a c ∩ iv b d = iv b c := by
    ext m
    simp only [Finset.mem_inter,mem_iv hc,mem_iv hd]
    constructor
    · rintro ⟨⟨_,h1⟩,⟨h2,_⟩⟩
      exact ⟨h2,h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨hab.trans h1,h2⟩,⟨h1,h2.trans hcd⟩⟩
  have hUnion : iv a c ∪ iv b d = iv a d := by
    ext m
    simp only [Finset.mem_union,mem_iv hc,mem_iv hd]
    constructor
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact ⟨h1,h2.trans hcd⟩
      · exact ⟨hab.trans h1,h2⟩
    · rintro ⟨h1,h2⟩
      by_cases h : (m:ℝ) ≤ c
      · exact Or.inl ⟨h1,h⟩
      · exact Or.inr ⟨hbc.trans (le_of_not_ge h),h2⟩
  simpa only [hInter,hUnion,add_comm (rank (iv a d))] using rank_submodular aug (iv a c) (iv b d)

noncomputable def normalized (a b : ℝ) (n : ℕ) : ℝ :=
  (rank (iv (a*n) (b*n)) : ℝ)/n

def FixedLimits (f : ℝ → ℝ) : Prop :=
  ∀ c > 1, Tendsto (normalized 1 c) atTop (𝓝 (f c))

end OSP.ERDOS_POMERANCE
namespace OSP.ERDOS_POMERANCE
open Set Filter
open scoped Topology

theorem eventual_nat_pos : ∀ᶠ n : ℕ in atTop, (0:ℝ) < n := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact_mod_cast (by omega : 0<n)

theorem inv_nat_tends : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := by
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem scaled_limit {f : ℝ → ℝ} (hF : FixedLimits f) (h1 : f 1=0) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (normalized a b) atTop (𝓝 (a*f (b/a))) := by
  rcases hab.eq_or_lt with he|he
  · subst b
    have hss : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := inv_nat_tends
    have hnz : a/a=1 := div_self ha.ne'
    rw [hnz,h1,mul_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hss
    · filter_upwards with n
      unfold normalized
      positivity
    · filter_upwards [eventual_nat_pos] with n hn
      unfold normalized
      apply div_le_div_of_nonneg_right _ hn.le
      have hc := iv_card (show 0≤a*(n:ℝ) by positivity) (le_refl (a*(n:ℝ)))
      have hh := rank_le (iv (a*(n:ℝ)) (a*(n:ℝ)))
      have hcast : (rank (iv (a*(n:ℝ)) (a*(n:ℝ))) : ℝ) ≤ (iv (a*(n:ℝ)) (a*(n:ℝ))).card := by exact_mod_cast hh
      linarith
  · let k := fun n : ℕ => ⌈a*(n:ℝ)⌉₊
    let c := b/a
    have hc : 1 < c := (lt_div_iff₀ ha).mpr (by simpa using he)
    have hk0 (n : ℕ) : a*(n:ℝ) ≤ (k n:ℝ) := Nat.le_ceil _
    have hk1 (n : ℕ) : (k n:ℝ) ≤ a*(n:ℝ)+1 :=
      (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ a*n)).le
    have hct : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
    have hkt : Tendsto k atTop atTop := by
      apply tendsto_atTop.mpr
      intro m
      filter_upwards [(tendsto_atTop.mp hct (m:ℝ))] with n hn
      exact_mod_cast hn.trans (hk0 n)
    have hkdiv : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 a) := by
      have hup := (tendsto_const_nhds (x := a)).add inv_nat_tends
      rw [add_zero] at hup
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      · filter_upwards [eventual_nat_pos] with n hn
        exact (le_div_iff₀ hn).mpr (hk0 n)
      · filter_upwards [eventual_nat_pos] with n hn
        apply (div_le_iff₀ hn).mpr
        have hh : ((1:ℝ)/(n:ℝ))*(n:ℝ)=1 := by field_simp
        rw [add_mul,hh]
        exact hk1 n
    let z := fun n : ℕ => (rank (iv (k n:ℝ) (c*k n)) : ℝ)/n
    have hz : Tendsto z atTop (𝓝 (a*f c)) := by
      have hh := ((hF c hc).comp hkt).mul hkdiv
      rw [mul_comm] at hh
      apply hh.congr'
      filter_upwards [eventual_nat_pos] with n hn
      have hk' : 0 < (k n:ℝ) := lt_of_lt_of_le (mul_pos ha hn) (hk0 n)
      dsimp [z, Function.comp, normalized]
      rw [one_mul]
      field_simp
    have hcc : c*a=b := by dsimp [c]; field_simp
    have heps' : Tendsto (fun n : ℕ => (c+1)/n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv,one_div] using (inv_nat_tends.const_mul (c+1))
    have hlow := hz.sub heps'
    have hhigh := hz.add heps'
    rw [sub_zero] at hlow
    rw [add_zero] at hhigh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    · filter_upwards [eventual_nat_pos] with n hn
      have h1 := interval_discrepancy (show 0 ≤ a*(n:ℝ) by positivity) (hk0 n)
        (mul_le_mul_of_nonneg_right he.le hn.le)
        (show b*(n:ℝ) ≤ c*k n by have hh := mul_le_mul_of_nonneg_left (hk0 n) (by linarith : 0 ≤ c); nlinarith)
      have h2 := mul_le_mul_of_nonneg_left (hk1 n) (by linarith : 0 ≤ c)
      dsimp [z,normalized]
      rw [← sub_div]
      apply (div_le_div_iff_of_pos_right hn).mpr
      nlinarith [h1.2]
    · filter_upwards [eventual_nat_pos] with n hn
      have hcb : b*(n:ℝ) ≤ c*k n := by
        have hh := mul_le_mul_of_nonneg_left (hk0 n) (by linarith : 0 ≤ c)
        nlinarith
      have h1 := interval_discrepancy (show 0 ≤ a*(n:ℝ) by positivity) (hk0 n)
        (mul_le_mul_of_nonneg_right he.le hn.le) hcb
      dsimp [z,normalized]
      rw [← add_div]
      apply (div_le_div_iff_of_pos_right hn).mpr
      linarith [h1.1,hk1 n,hc]

theorem normalized_rect {f : ℝ → ℝ} (aug : Augmentation) (hF : FixedLimits f) (hf : f 1=0) :
    Rect f := by
  intro r y z hr hry hyz
  have hr0 : 0 < r := by linarith
  have hry0 : (1:ℝ) ≤ y := hr.trans hry
  have hf1 := scaled_limit hF hf (by norm_num : (0:ℝ)<1) hry0
  have hf2 := scaled_limit hF hf hr0 (hry.trans hyz)
  have hf3 := scaled_limit hF hf hr0 hry
  have hf4 := scaled_limit hF hf (by norm_num : (0:ℝ)<1) (hry0.trans hyz)
  simp only [one_mul,div_one] at hf1 hf4
  apply le_of_tendsto_of_tendsto (hf3.add hf4) (hf1.add hf2)
  filter_upwards [eventual_nat_pos] with n hn
  have hh := interval_rank_rectangle aug (show 0 ≤ (1:ℝ)*(n:ℝ) by positivity)
    (mul_le_mul_of_nonneg_right hr hn.le) (mul_le_mul_of_nonneg_right hry hn.le)
    (mul_le_mul_of_nonneg_right hyz hn.le)
  unfold normalized
  rw [← add_div,← add_div]
  apply (div_le_div_iff_of_pos_right hn).mpr
  exact_mod_cast hh

end OSP.ERDOS_POMERANCE
namespace OSP.ERDOS_POMERANCE
open Set Filter
open scoped Topology

theorem limit_lipschitz {f : ℝ → ℝ} (hF : FixedLimits f) (hf : f 1=0) :
    LipschitzOnWith 1 f (Ici 1) := by
  have haux : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      0 ≤ f b-f a ∧ f b-f a ≤ b-a := by
    intro a b ha hab
    have hA := scaled_limit hF hf (by norm_num : (0:ℝ)<1) ha
    have hB := scaled_limit hF hf (by norm_num : (0:ℝ)<1) (ha.trans hab)
    simp only [one_mul,div_one] at hA hB
    have hdiff := hB.sub hA
    have hup := (tendsto_const_nhds (x := b-a)).add inv_nat_tends
    rw [add_zero] at hup
    constructor
    · apply ge_of_tendsto hdiff
      filter_upwards [eventual_nat_pos] with n hn
      have hs : iv ((1:ℝ)*n) (a*n) ⊆ iv ((1:ℝ)*n) (b*n) := by
        intro m hm
        have hh := (mem_iv (by positivity : 0≤a*(n:ℝ))).mp hm
        exact (mem_iv (mul_nonneg (by linarith : 0 ≤ b) hn.le)).mpr
          ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right hab hn.le)⟩
      have hr : (rank (iv ((1:ℝ)*n) (a*n)):ℝ) ≤ rank (iv ((1:ℝ)*n) (b*n)) := by
        exact_mod_cast rank_mono hs
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right hr hn.le)
    · apply le_of_tendsto_of_tendsto hdiff hup
      filter_upwards [eventual_nat_pos] with n hn
      have h1 := (interval_discrepancy (show 0 ≤ (1:ℝ)*(n:ℝ) by positivity) le_rfl
        (mul_le_mul_of_nonneg_right ha hn.le) (mul_le_mul_of_nonneg_right hab hn.le)).2
      dsimp [normalized]
      rw [← sub_div]
      apply (div_le_iff₀ hn).mpr
      have hh : ((1:ℝ)/(n:ℝ))*(n:ℝ)=1 := by field_simp
      rw [add_mul,hh]
      nlinarith
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total a b with h|h
  · have hh := haux a b ha h
    rw [abs_of_nonpos (by linarith [hh.1] : f a-f b ≤ 0),
      abs_of_nonpos (by linarith : a-b ≤ 0)]
    linarith [hh.2]
  · have hh := haux b a hb h
    rw [abs_of_nonneg hh.1,abs_of_nonneg (by linarith : 0 ≤ a-b)]
    exact hh.2

end OSP.ERDOS_POMERANCE

open Set Filter
open scoped Topology Classical
namespace OSP.ERDOS_POMERANCE

theorem rank_proper_half (s : Finset ℕ) {b : ℕ} (hb : ∀ z ∈ s, z ≤ b) :
    rank s ≤ b/2 := by
  obtain ⟨t,ht,⟨d,hd,hpr⟩,he⟩ := rank_realized s
  have hmaps : Set.MapsTo d (↑t : Set ℕ) (↑(Finset.Icc 1 (b/2)) : Set ℕ) := by
    intro z hz
    obtain ⟨hd0,hdz,hdvd⟩ := hpr z hz
    obtain ⟨k,hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      interval_cases k
      · rw [Nat.mul_zero] at hk
        omega
      · rw [Nat.mul_one] at hk
        omega
    have hbound := hb z (ht hz)
    have hz2 : 2*d z ≤ z := by
      calc
        2*d z ≤ d z*k := (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hk2)
        _ = z := hk.symm
    apply Finset.mem_Icc.mpr
    omega
  have hh := Finset.card_le_card_of_injOn d hmaps hd
  simp [Nat.card_Icc] at hh
  omega

noncomputable def feasible (n : ℕ) (α : ℝ) (L : ℕ) : Prop :=
  α*L ≤ (rank (Finset.Icc n (n+L)):ℝ)

theorem feasible_bound {n L : ℕ} {α : ℝ} (ha : 1/2 < α) (h : feasible n α L) :
    (L:ℝ) ≤ n/(2*α-1) := by
  unfold feasible at h
  have hpos : 0 < 2*α-1 := by linarith
  apply (le_div_iff₀ hpos).mpr
  have hh := rank_proper_half (Finset.Icc n (n+L)) (fun z hz => (Finset.mem_Icc.mp hz).2)
  have hhNat : 2*rank (Finset.Icc n (n+L)) ≤ n+L := by omega
  have hhR : (2:ℝ)*rank (Finset.Icc n (n+L)) ≤ n+L := by exact_mod_cast hhNat
  linarith

noncomputable def maxLength (n : ℕ) (α : ℝ) : ℕ :=
  Nat.findGreatest (feasible n α) ⌊(n:ℝ)/(2*α-1)⌋₊

theorem maxLength_feasible (n : ℕ) (α : ℝ) : feasible n α (maxLength n α) := by
  unfold maxLength
  apply Nat.findGreatest_spec (m := 0) (Nat.zero_le _)
  unfold feasible
  simp

theorem feasible_le_maxLength {n L : ℕ} {α : ℝ} (ha : 1/2 < α) (h : feasible n α L) :
    L ≤ maxLength n α := by
  unfold maxLength
  exact Nat.le_findGreatest
    ((Nat.le_floor_iff (by exact div_nonneg (by positivity) (by linarith))).mpr
      (feasible_bound ha h)) h

end OSP.ERDOS_POMERANCE
namespace OSP.ERDOS_POMERANCE
open Set Filter
open scoped Topology Classical

theorem nat_interval_eq (n L : ℕ) :
    iv (n:ℝ) ((n:ℝ)+L) = Finset.Icc n (n+L) := by
  unfold iv
  rw [Nat.ceil_natCast,← Nat.cast_add,Nat.floor_natCast]

theorem moving_limit {f : ℝ → ℝ} (hF : FixedLimits f) {t : ℝ} (ht : 0 < t)
    (n L : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hLt : Tendsto (fun j => (L j:ℝ)/n j) atTop (𝓝 t)) :
    Tendsto (fun j => (rank (Finset.Icc (n j) (n j+L j)):ℝ)/n j) atTop (𝓝 (f (1+t))) := by
  have hfixed := (hF (1+t) (by linarith)).comp hn
  have herror := ((hLt.sub (tendsto_const_nhds (x := t))).abs).add (inv_nat_tends.comp hn)
  simp only [sub_self,abs_zero,zero_add] at herror
  have hlow := hfixed.sub herror
  have hhigh := hfixed.add herror
  rw [sub_zero] at hlow
  rw [add_zero] at hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  all_goals
    filter_upwards [hn.eventually eventual_nat_pos] with j hj
    change _ ≤ _
    rw [← nat_interval_eq]
    dsimp [Function.comp,normalized]
    rw [one_mul]
    have ht0 : 0 ≤ t := ht.le
    have hA : (n j:ℝ) ≤ (n j:ℝ)+L j := by linarith [show (0:ℝ) ≤ L j by positivity]
    have hB : (n j:ℝ) ≤ (1+t)*(n j:ℝ) := by nlinarith
    have haux : ((L j:ℝ)/n j-t)*(n j:ℝ) = L j - t*n j := by
      field_simp
    have hunit : ((1:ℝ)/n j)*(n j:ℝ)=1 := by field_simp
    have herr : |(L j:ℝ)/n j-t| *(n j:ℝ) = |(L j:ℝ)-t*n j| := by
      rw [← haux,abs_mul,abs_of_nonneg hj.le]
    let X := rank (iv (n j:ℝ) ((n j:ℝ)+L j))
    let Y := rank (iv (n j:ℝ) ((1+t)*(n j:ℝ)))
    have hb1 : (X:ℝ)-(Y:ℝ) ≤ |(L j:ℝ)-t*n j|+1 := by
      dsimp [X,Y]
      rcases le_total ((n j:ℝ)+L j) ((1+t)*(n j:ℝ)) with he|he
      · have hh := (interval_discrepancy hj.le le_rfl hA he).1
        linarith [abs_nonneg ((L j:ℝ)-t*n j)]
      · have hh := (interval_discrepancy hj.le le_rfl hB he).2
        linarith [le_abs_self ((L j:ℝ)-t*n j)]
    have hb2 : (Y:ℝ)-(X:ℝ) ≤ |(L j:ℝ)-t*n j|+1 := by
      dsimp [X,Y]
      rcases le_total ((n j:ℝ)+L j) ((1+t)*(n j:ℝ)) with he|he
      · have hh := (interval_discrepancy hj.le le_rfl hA he).2
        linarith [neg_abs_le ((L j:ℝ)-t*n j)]
      · have hh := (interval_discrepancy hj.le le_rfl hB he).1
        linarith [abs_nonneg ((L j:ℝ)-t*n j)]
  · change (Y:ℝ)/n j - (|(L j:ℝ)/n j-t|+1/n j) ≤ (X:ℝ)/n j
    have hh : (Y:ℝ)/n j ≤ (X:ℝ)/n j + (|(L j:ℝ)/n j-t|+1/n j) := by
      apply (div_le_iff₀ hj).mpr
      rw [add_mul,add_mul,herr,hunit]
      have hX : ((X:ℝ)/n j)*n j = X := by field_simp
      rw [hX]
      linarith
    linarith
  · change (X:ℝ)/n j ≤ (Y:ℝ)/n j + (|(L j:ℝ)/n j-t|+1/n j)
    apply (div_le_iff₀ hj).mpr
    rw [add_mul,add_mul,herr,hunit]
    have hY : ((Y:ℝ)/n j)*n j = Y := by field_simp
    rw [hY]
    linarith

theorem floor_ratio_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (⌊t*(n:ℝ)⌋₊:ℝ)/n) atTop (𝓝 t) := by
  have hlow := (tendsto_const_nhds (x := t)).sub inv_nat_tends
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventual_nat_pos] with n hn
    apply (le_div_iff₀ hn).mpr
    have hh : ((1:ℝ)/n)*(n:ℝ)=1 := by field_simp
    rw [sub_mul,hh]
    have hf := Nat.self_sub_floor_lt_one (t*(n:ℝ))
    linarith
  · filter_upwards [eventual_nat_pos] with n hn
    exact (div_le_iff₀ hn).mpr (Nat.floor_le (by positivity))

theorem inverse_length_limit {f : ℝ → ℝ} (hF : FixedLimits f)
    (hs : StrictAntiOn (proportion f) (Ioi 1))
    {α γ : ℝ} (ha : 1/2 < α) (hg : 0 < γ) (he : proportion f (1+γ)=α) :
    Tendsto (fun n : ℕ => (maxLength n α:ℝ)/n) atTop (𝓝 γ) := by
  let Q := fun n : ℕ => (maxLength n α:ℝ)/n
  have hfeas (n : ℕ) := maxLength_feasible n α
  have hmax : ∀ᶠ n : ℕ in atTop, Q n ≤ 1/(2*α-1) := by
    filter_upwards [eventual_nat_pos] with n hn
    have h := feasible_bound ha (hfeas n)
    change (maxLength n α:ℝ)/n ≤ 1/(2*α-1)
    apply (div_le_iff₀ hn).mpr
    rw [div_mul_eq_mul_div,one_mul]
    exact h
  apply tendsto_order.mpr
  constructor
  · intro a ha'
    let t := (max a 0 + γ)/2
    have htt : 0 < t := by dsimp [t]; linarith [le_max_right a 0]
    have htg : t < γ := by
      have hm : max a 0 < γ := max_lt ha' hg
      dsimp [t]; linarith
    have hat : a < t := by
      dsimp [t]; linarith [le_max_left a 0]
    have hq := hs (show 1+t∈Ioi 1 by change 1<1+t; linarith)
      (show 1+γ∈Ioi 1 by change 1<1+γ; linarith) (by linarith)
    rw [he] at hq
    have hf : α*t < f (1+t) := by
      unfold proportion at hq
      rw [show 1+t-1=t by ring] at hq
      exact (lt_div_iff₀ htt).mp hq
    let J := fun n : ℕ => ⌊t*(n:ℝ)⌋₊
    have hJ := floor_ratio_limit htt.le
    have hm := moving_limit hF htt id J tendsto_id hJ
    have hless := (tendsto_const_nhds.mul hJ).eventually_lt hm hf
    have hlo : ∀ᶠ n : ℕ in atTop, a < (J n:ℝ)/n := hJ.eventually (Ioi_mem_nhds hat)
    filter_upwards [hless,hlo,eventual_nat_pos] with n hl hh hn
    change α*((J n:ℝ)/n) < _ at hl
    have hr : feasible n α (J n) := by
      unfold feasible
      rw [mul_div_assoc'] at hl
      exact ((div_lt_div_iff_of_pos_right hn).mp hl).le
    have hle' := feasible_le_maxLength ha hr
    exact hh.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hle') hn.le)
  · intro b hb
    by_contra! hbad
    have hfreq : ∃ᶠ n in atTop, Q n ∈ Icc b (1/(2*α-1)) := by
      exact (show ∃ᶠ n in atTop, b≤Q n from hbad).and_eventually hmax
    obtain ⟨t,ht,φ,hφ,hLt⟩ := isCompact_Icc.tendsto_subseq' hfreq
    have htg : γ < t := hb.trans_le ht.1
    have htp : 0 < t := hg.trans htg
    have hn := hφ.tendsto_atTop
    have hLim := moving_limit hF htp φ (fun j => maxLength (φ j) α) hn hLt
    have hle := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := α)).mul hLt) hLim
      (by
        filter_upwards [hn.eventually eventual_nat_pos] with n hnp
        have hv := hfeas (φ n)
        unfold feasible at hv
        change α*((maxLength (φ n) α:ℝ)/φ n) ≤ _
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hv hnp.le)
    have hq := hs (show 1+γ∈Ioi 1 by change 1<1+γ; linarith)
      (show 1+t∈Ioi 1 by change 1<1+t; linarith) (by linarith)
    rw [he] at hq
    unfold proportion at hq
    rw [show 1+t-1=t by ring] at hq
    exact (not_lt_of_ge hle) ((div_lt_iff₀ htp).mp hq)

end OSP.ERDOS_POMERANCE

open Set Filter
open scoped Topology
namespace OSP.ERDOS_POMERANCE

/-- Published inputs: Theorems 5.1 and 5.2(ii)–(iii) of Erdős–Pomerance,
    *Utilitas Mathematica* 24 (1983), 45–65. The value at 1 is our normalization. -/
structure EPInput (δ : ℝ → ℝ) : Prop where
  normalized_one : δ 1 = 0
  fixed_limits : FixedLimits δ
  below_one : ∀ c > 1, proportion δ c < 1
  near_one : Tendsto (proportion δ) (𝓝[>] (1:ℝ)) (𝓝 1)
  at_infinity : Tendsto (proportion δ) atTop (𝓝 (1/2:ℝ))

/-- The full reduction in the note's theorem: actual proper-divisor matchings,
    exact finite maximum, concavity, strict normalized monotonicity, and the
    unique inverse length and its asymptotic. The augmentation input is the
    exact finite transversal-matroid exchange property of Edmonds–Fulkerson. -/
theorem erdos_pomerance {δ : ℝ → ℝ} (aug : Augmentation) (ep : EPInput δ) :
    ConcaveOn ℝ (Ici 1) δ ∧ StrictAntiOn (proportion δ) (Ioi 1) ∧
    ∀ α : ℝ, 1/2 < α → α < 1 →
      ∃! γ : ℝ, 0 < γ ∧ proportion δ (1+γ)=α ∧
        Tendsto (fun n : ℕ => (maxLength n α:ℝ)/n) atTop (𝓝 γ) := by
  have hcont := (limit_lipschitz ep.fixed_limits ep.normalized_one).continuousOn
  have hc := concave_of_rect hcont (normalized_rect aug ep.fixed_limits ep.normalized_one)
  have hs := strict_ratio hc ep.normalized_one ep.below_one ep.near_one
  refine ⟨hc,hs,?_⟩
  intro α ha hb
  obtain ⟨γ,hγ,huniq⟩ := inverse_root hcont hs ep.near_one ep.at_infinity ha hb
  exact ⟨γ,⟨hγ.1,hγ.2,inverse_length_limit ep.fixed_limits hs ha hγ.1 hγ.2⟩,
    fun t ht => huniq t ⟨ht.1,ht.2.1⟩⟩

#print axioms erdos_pomerance
#print axioms maxLength_feasible
#print axioms feasible_le_maxLength
end OSP.ERDOS_POMERANCE
