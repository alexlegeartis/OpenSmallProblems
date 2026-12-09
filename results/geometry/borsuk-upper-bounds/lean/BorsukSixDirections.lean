import BorsukSixExtras
open scoped BigOperators
namespace OSP.Borsuk

abbrev SixLensLabel := AcuteLabel 5 ⊕ (Bool × Bool)

def evenFrame5 (e : EvenWord 5) := signedFrame (fun i => wordSign (e.1 i))

def sixLo (l : AcuteLabel 5) (x : Fin 5 → ℝ) : Prop :=
  match l with
  | Sum.inl (j,b) => AxisFiveNormal (547/500) j (wordSign b) x
  | Sum.inr e => LowerHalf (547/500) (evenFrame5 e x)

def sixMidHalf (x : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 7/10) ∨
  ∃ (j : Fin 5) (a : ℝ), 0 ≤ a ∧ a ≤ 81/250 ∧ x j = -a ∧ ∀ k, k≠j → a ≤ x k ∧ x k ≤ 7/10

def sixMid (l : AcuteLabel 5) (x : Fin 5 → ℝ) : Prop :=
  match l with
  | Sum.inl (j,b) => 7/10 ≤ wordSign b*x j
  | Sum.inr e => sixMidHalf (evenFrame5 e x)

def sixUp (l : AcuteLabel 5) (x : Fin 5 → ℝ) : Prop :=
  match l with
  | Sum.inl (j,b) => (∑ k ∈ Finset.univ.erase j,|x k|) ≤ wordSign b*x j
  | Sum.inr e => (∀ k, 0 ≤ evenFrame5 e x k) ∧ CornerValid (evenFrame5 e x)

def extraSign (b : Bool × Bool) (x : Fin 5 → ℝ) : Prop :=
  ∃ e : Fin 5 → Bool, (∏ k, signFiveInt (e k))=(-1:ℤ) ∧
    e 3=b.1 ∧ e 4=b.2 ∧ ∀ k,wordSign (e k)*x k=|x k|

def sixAtStage (l : SixLensLabel) (z : ℝ) (x : Fin 5 → ℝ) : Prop :=
  match l with
  | Sum.inl k => (z ≤ 73/200 ∧ sixLo k x) ∨
      (73/200 ≤ z ∧ z ≤ 53/125 ∧ sixMid k x) ∨
      (53/125 ≤ z ∧ z ≤ 3/5 ∧ sixUp k x)
  | Sum.inr b => (73/200 ≤ z ∧ z ≤ 53/125 ∧ extraSign b x ∧ ∀ i,81/250 ≤ |x i|) ∨
      (53/125 ≤ z ∧ extraSign b x) ∨ (3/5 ≤ z ∧ b=(false,false))

theorem as_extra_odd {x : Fin 5 → ℝ} (hp : (∏ k,coordSign x k)= -1) :
    ∃ b, extraSign b x := by
  let e (i : Fin 5) : Bool := decide (x i<0)
  have he (i : Fin 5) : wordSign (e i)=coordSign x i := by by_cases h:x i<0 <;> simp [e,wordSign,coordSign,h]
  have hE : (∏ k, (signFiveInt (e k):ℝ)) = -1 := by
    have h (i : Fin 5) : (signFiveInt (e i):ℝ)=wordSign (e i) := by cases e i <;> norm_num [signFiveInt,wordSign]
    simpa only [h,he] using hp
  refine ⟨(e 3,e 4),e,?_,rfl,rfl,?_⟩
  · exact_mod_cast hE
  · intro k
    rw [he,coordSign_abs]

theorem six_direction_cover (x : Fin 5 → ℝ) (z : ℝ) : ∃ l, sixAtStage l z x := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 5 => |x i|)
    ⟨0,Finset.mem_univ _⟩
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 5 => |x i|)
    ⟨0,Finset.mem_univ _⟩
  let b := decide (x j<0)
  have hb : wordSign b*x j=|x j| := by
    have he : wordSign b=coordSign x j := by by_cases h:x j<0 <;> simp [b,wordSign,coordSign,h]
    rw [he,coordSign_abs]
  by_cases hL : z ≤ 73/200
  · rcases lower_half_normal_cover x with ⟨k,c,hm⟩|⟨w,hw⟩
    · exact ⟨Sum.inl (Sum.inl (k,c)),Or.inl ⟨hL,hm⟩⟩
    · exact ⟨Sum.inl (Sum.inr w),Or.inl ⟨hL,hw⟩⟩
  by_cases hM : z ≤ 53/125
  · have hL' : (73/200:ℝ) ≤ z := le_of_not_ge hL
    by_cases hj' : (7/10:ℝ) ≤ |x j|
    · refine ⟨Sum.inl (Sum.inl (j,b)),Or.inr (Or.inl ⟨hL',hM,?_⟩)⟩
      change 7/10 ≤ wordSign b*x j
      rwa [hb]
    · have hj'' (i : Fin 5) : |x i| ≤ 7/10 := (hj i (Finset.mem_univ _)).trans (le_of_not_ge hj')
      rcases coordSign_cases x with hp|hn
      · obtain ⟨e,he⟩ := signedWord (coordSign_sq x) hp
        refine ⟨Sum.inl (Sum.inr e),Or.inr (Or.inl ⟨hL',hM,Or.inl (fun i => ?_)⟩)⟩
        have hsi : evenFrame5 e x i = |x i| := by
          change wordSign (e.1 i)*x i = |x i|
          rw [congrFun he i,coordSign_abs]
        rw [hsi]
        exact ⟨abs_nonneg _,hj'' i⟩
      · by_cases ht' : |x t| ≤ 81/250
        · let E := flipAt (coordSign x) t
          have he : (∏ i,E i)=1 := by dsimp [E]; rw [prod_flip,hn,neg_neg]
          have he₂ (i : Fin 5) : (E i)^2=1 := by by_cases h:i=t <;> simp [E,flipAt,h,coordSign_sq]
          obtain ⟨e,hE⟩ := signedWord he₂ he
          have hSi (i : Fin 5) : evenFrame5 e x i = if i=t then -|x i| else |x i| := by
            change wordSign (e.1 i)*x i = _
            rw [congrFun hE i]
            by_cases h:i=t <;> simp [E,flipAt,h,coordSign_abs,neg_mul]
          refine ⟨Sum.inl (Sum.inr e),Or.inr (Or.inl ⟨hL',hM,Or.inr ⟨t,|x t|,abs_nonneg _,ht',?_,?_⟩⟩)⟩
          · rw [hSi,if_pos rfl]
          · intro k hk
            rw [hSi,if_neg hk]
            exact ⟨ht k (Finset.mem_univ _),hj'' k⟩
        · obtain ⟨c,hc⟩ := as_extra_odd hn
          exact ⟨Sum.inr c,Or.inl ⟨hL',hM,hc,fun k => (le_of_not_ge ht').trans (ht k (Finset.mem_univ _))⟩⟩
  by_cases hU : z ≤ 3/5
  · have hM' : (53/125:ℝ) ≤ z := le_of_not_ge hM
    rcases coordSign_cases x with hp|hn
    · have hw := Finset.sum_erase_add Finset.univ (fun k => |x k|) (Finset.mem_univ j)
      by_cases hA : (∑ k ∈ Finset.univ.erase j,|x k|) ≤ |x j|
      · refine ⟨Sum.inl (Sum.inl (j,b)),Or.inr (Or.inr ⟨hM',hU,?_⟩)⟩
        change (∑ k ∈ Finset.univ.erase j,|x k|) ≤ wordSign b*x j
        rwa [hb]
      · obtain ⟨e,he⟩ := signedWord (coordSign_sq x) hp
        have hsi (i : Fin 5) : evenFrame5 e x i = |x i| := by
          change wordSign (e.1 i)*x i = |x i|
          rw [congrFun he i,coordSign_abs]
        refine ⟨Sum.inl (Sum.inr e),Or.inr (Or.inr ⟨hM',hU, ?_⟩)⟩
        change (∀ i,0 ≤ evenFrame5 e x i) ∧ CornerValid (evenFrame5 e x)
        simp only [CornerValid,hsi,abs_abs]
        refine ⟨fun i => abs_nonneg _,fun i k _ => add_nonneg (abs_nonneg _) (abs_nonneg _),fun i => ?_⟩
        have h := hj i (Finset.mem_univ _)
        linarith only [h,hw,lt_of_not_ge hA]
    · obtain ⟨c,hc⟩ := as_extra_odd hn
      exact ⟨Sum.inr c,Or.inr (Or.inl ⟨hM',hc⟩)⟩
  · exact ⟨Sum.inr (false,false),Or.inr (Or.inr ⟨le_of_not_ge hU,rfl⟩)⟩

#print axioms six_direction_cover
end OSP.Borsuk
