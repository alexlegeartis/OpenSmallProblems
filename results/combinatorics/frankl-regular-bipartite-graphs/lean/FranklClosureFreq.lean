import FranklBadTape

open Finset
namespace OSP.Frankl.ReadScheme
noncomputable section
set_option maxHeartbeats 1500000

variable {P I β : Type} [Fintype P] [Fintype I] [Fintype β]
  [DecidableEq P] [DecidableEq I] [DecidableEq β] [SemilatticeSup β]
variable (S : ReadScheme P I) {k : ℕ}

theorem closure_frequency_bound (hk : 0<k) (data : β→I→Prop) (mark : β→Prop)
    (i₀ : I) (hmark : ∀ b,mark b↔data b i₀)
    (hd : ∀ a b i, data (a⊔b) i↔data a i∨data b i)
    (hm : ∀ a b, mark (a⊔b)↔mark a∨mark b)
    (q : P→β→ℚ) (m : P→β→ℕ) (hq : ∀ p b,0<q p b)
    (hn : ∀ p,∑ b,q p b=1) (hmon : ∀ p, Monotone (q p))
    (hmc : ∀ p,∑ b,m p b=k) (hmatch : ∀ p b,(m p b:ℚ)=(k:ℚ)*q p b)
    (hinj : Function.Injective (S.edge data mark m (k:=k)))
    {θ δ η : ℝ} (hθ : θ≤1) (hδ : 0<δ) (hη : 0<η) (hη1 : η≤1)
    (hMargin : δ + η < θ - ((Fintype.card P:ℝ)+1)*η)
    (hSmall : ((2*Fintype.card P*Fintype.card I:ℝ)*
      ((k:ℝ)+1)^(Fintype.card β*Fintype.card P))*Real.exp (-(k:ℝ)*η^2/4) ≤ η)
    (hCal : ∀ p i, (eventMean (q p) (fun b=>¬data b i):ℝ) *
      ∏ r : {r // r∈S.mask p i}, (eventMean (q r.1) (fun b=>¬mark b):ℝ) = θ) :
    ∀ o : S.Coord k,
      δ < (S.countAbsent (UnionClosure (S.edge data mark m (k:=k))) o : ℝ)/
      (UnionClosure (S.edge data mark m (k:=k))).card := by
  classical
  let U := UnionClosure (S.edge data mark m (k:=k))
  let T := tapeTypes (k:=k) m
  let φ := S.output data mark (k:=k)
  let D := Fintype.card β*Fintype.card P
  let B := ((k:ℝ)+1)^D
  let ζ := θ - ((Fintype.card P:ℝ)+1)*η
  have hζ0 : 0≤ζ := by dsimp [ζ]; linarith
  have hζ1 : ζ≤1 := by
    dsimp [ζ]
    have : 0≤((Fintype.card P:ℝ)+1)*η := by positivity
    linarith
  have hT : T.Nonempty := tapeTypes_nonempty m hmc
  obtain ⟨w₀,hw₀⟩ := hT
  let base := tapeWeight q w₀
  have hpos : 0<base := by
    unfold base tapeWeight wordWeight
    exact prod_pos fun p _ => prod_pos fun j _ => hq p (w₀ p j)
  have hbase (w : P→Fin k→β) (hw : w∈T) : tapeWeight q w=base :=
    (tapeTypes_const_weight q m hw).trans (tapeTypes_const_weight q m hw₀).symm
  have hT : T.Nonempty := ⟨w₀,hw₀⟩
  have hInj : Set.InjOn φ (T : Set (P→Fin k→β)) := by
    intro w hw v hv he
    have h : (⟨w,hw⟩ : OutTape (k:=k) m) = ⟨v,hv⟩ := hinj he
    exact congrArg Subtype.val h
  have hU : T.image φ ⊆ U := by
    intro Z hZ
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hZ
    apply mem_unionClosure.mpr
    refine ⟨{⟨w,hw⟩},?_⟩
    ext o
    simp [φ]
  have hUne : U.Nonempty := ⟨∅,empty_mem_unionClosure _⟩
  have hw0 (w : P→Fin k→β) : 0≤tapeWeight q w := by
    unfold tapeWeight wordWeight
    exact prod_nonneg fun p _ => prod_nonneg fun j _ => (hq p (w p j)).le
  have hUinv : S.ClosureInvariant U := S.unionClosure_invariant data mark m
  have hTmass : 1≤B*((∑ w∈T,tapeWeight q w : ℚ):ℝ) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr (tapeTypes_mass_bound q m hk hn hmc hmatch)
    push_cast at hh
    simpa only [B,D,T,Rat.cast_sum] using hh
  have hTpos : 0<((∑ w∈T,tapeWeight q w : ℚ):ℝ) := by
    have hB : 0≤B := by positivity
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hB hh]
  intro o
  obtain ⟨p,i,x⟩ := o
  let E := U.filter fun Z=>S.orbitRate Z p i<ζ
  have hUE : U∩E=E := inter_eq_right.mpr (filter_subset ..)
  have hL (Z : Finset (S.Coord k)) (hZ : Z∈U∩E) :
      ∃ w,φ w=Z ∧ base≤tapeWeight q w := by
    have hBad := (mem_filter.mp (mem_inter.mp hZ).2).2
    have hnZ : Z.Nonempty := by
      by_contra h
      have e := not_nonempty_iff_eq_empty.mp h
      rw [e,S.orbitRate_empty hk] at hBad
      exact (not_lt_of_ge hζ1) hBad
    exact S.closure_representative data mark hd hm m q hmon (fun p b=>(hq p b).le)
      base hbase Z (mem_inter.mp hZ).1 hnZ
  have hEx := weighted_exception φ (tapeWeight q) hw0 T U E hT hpos hbase hInj hU hL
  rw [hUE] at hEx
  have hfilter : univ.filter (fun w => φ w∈E) ⊆
      badTapes k data q η := by
    unfold badTapes
    intro w hw
    have hBad := (mem_filter.mp (mem_filter.mp hw).2).2
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
    have hc := S.output_rate_near hk data mark i₀ hmark q
      (fun p b=>(hq p b).le) hn hη.le w h p i
    rw [hCal p i] at hc
    have hh := (abs_le.mp hc).1
    dsimp [φ,ζ] at hBad
    linarith
  have hBadU := sum_le_sum_of_subset_of_nonneg hfilter (fun w _ _ => hw0 w)
  have hExpo := bad_tape_mass k data q (fun p b=>(hq p b).le) hn hη hη1
  have hNum : ((∑ w∈univ.filter (fun w=>φ w∈E),tapeWeight q w : ℚ):ℝ) ≤
      (2*Fintype.card P*Fintype.card I:ℝ)*Real.exp (-(k:ℝ)*η^2/4) :=
    (by exact_mod_cast hBadU : ((∑ w∈univ.filter (fun w=>φ w∈E),tapeWeight q w : ℚ):ℝ) ≤ _).trans hExpo
  have hD : (E.card:ℝ)/U.card ≤
      ((∑ w∈univ.filter (fun w=>φ w∈E),tapeWeight q w : ℚ):ℝ)/
        ((∑ w∈T,tapeWeight q w : ℚ):ℝ) := by
    have hr : ((E.card:ℚ)/U.card) ≤
        (∑ w∈univ.filter (fun w=>φ w∈E),tapeWeight q w)/(∑ w∈T,tapeWeight q w) := by
      convert hEx using 1 <;> congr
    have hh := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hh
    simpa only [Rat.cast_sum] using hh
  have hR : (E.card:ℝ)/U.card≤η := hD.trans (by
    apply (div_le_iff₀ hTpos).mpr
    have hB : 0<B := by positivity
    have hSmall' : (2*Fintype.card P*Fintype.card I:ℝ)*
        Real.exp (-(k:ℝ)*η^2/4)*B≤η := by
      calc
        _ = ((2*Fintype.card P*Fintype.card I:ℝ)*((k:ℝ)+1)^D)*Real.exp (-(k:ℝ)*η^2/4) := by dsimp [B]; ring
        _ ≤ _ := hSmall
    apply (le_of_mul_le_mul_right ?_ hB)
    exact (mul_le_mul_of_nonneg_right hNum hB.le).trans (hSmall'.trans (by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hTmass)])))
  have hMean := lower_mean_from_exception U hUne (fun Z=>S.orbitRate Z p i)
    (fun Z _=>S.orbitRate_nonneg Z p i) hζ0 hζ1 hR
  have hSize : (S.readOrbitSize p i k:ℝ)≠0 :=
    by exact_mod_cast (S.readOrbitSize_pos p i hk).ne'
  have hOcc := S.orbit_average_count hUinv p i x
  have hOcc' : (∑ Z∈U, ((S.orbitAbsentSet Z p i).card:ℝ)) =
      (S.readOrbitSize p i k:ℝ)*(S.countAbsent U ⟨p,i,x⟩:ℝ) := by exact_mod_cast hOcc
  have hId : (∑ Z∈U, S.orbitRate Z p i) =
      (S.countAbsent U ⟨p,i,x⟩:ℝ) := by
    simp only [orbitRate,← sum_div,hOcc']
    field_simp
  rw [hId] at hMean
  exact (show δ<ζ-η from by linarith).trans_le hMean

#print axioms closure_frequency_bound
end
end OSP.Frankl.ReadScheme
