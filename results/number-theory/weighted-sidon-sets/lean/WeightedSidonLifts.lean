import Init

namespace OSP.WeightedSidonLifts

/-- Equality of the unordered pairs, including repeated summands. -/
def SamePair {A : Type} (x y u v : A) : Prop :=
  (x=u ∧ y=v) ∨ (x=v ∧ y=u)

/-- Congruence modulo an integer, expressed using an exact witness. -/
def Cong (m x y : Int) : Prop := m ∣ (x-y)

theorem cong_symm {m x y : Int} (h : Cong m x y) : Cong m y x := by
  obtain ⟨n,hn⟩ := h
  exact ⟨-n,by grind⟩

theorem cong_trans {m x y z : Int} (h : Cong m x y) (k : Cong m y z) : Cong m x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b,by grind⟩

theorem cong_add {m x y u v : Int} (h : Cong m x u) (k : Cong m y v) : Cong m (x+y) (u+v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b,by grind⟩

theorem congruence_factors {a b x y : Int} (h : Cong (a*b) x y) : Cong a x y ∧ Cong b x y := by
  obtain ⟨z,hz⟩ := h
  exact ⟨⟨b*z,by grind⟩,⟨a*z,by grind⟩⟩

/-- Sum and product in the prime residue field determine the unordered pair.
The only input about primality is the usual product-divisibility property. -/
theorem same_field_pair (p x y u v : Int)
    (prime : ∀ a b : Int, p∣a*b → p∣a ∨ p∣b)
    (hs : Cong p (x+y) (u+v)) (hm : Cong p (x*y) (u*v)) :
    (Cong p x u ∧ Cong p y v) ∨ (Cong p x v ∧ Cong p y u) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hm
  have h : p∣(x-u)*(x-v) := ⟨x*a-b, by
    have e : (x-u)*(x-v)=x*((x+y)-(u+v))-(x*y-u*v) := by grind
    rw [e,ha,hb]
    grind⟩
  rcases prime _ _ h with h₁|h₂
  · obtain ⟨c,hc⟩ := h₁
    exact Or.inl ⟨⟨c,hc⟩,⟨a-c,by grind⟩⟩
  · obtain ⟨c,hc⟩ := h₂
    exact Or.inr ⟨⟨c,hc⟩,⟨a-c,by grind⟩⟩

/-- Supply the usual CRT data for Ruzsa's construction, with field residue
g^i and period p−1. Primitive-root and CRT existence remain external. -/
structure RuzsaSeed (I : Type) where
  p : Int
  pgt : 1<p
  residue : I → Int
  exponent : I → Int
  value : I → Int
  inRange : ∀ i, 0≤residue i ∧ residue i<p*(p-1)
  prime : ∀ a b : Int, p∣a*b → p∣a ∨ p∣b
  exponentCRT : ∀ i, Cong (p-1) (residue i) (exponent i)
  valueCRT : ∀ i, Cong p (residue i) (value i)
  valueInject : ∀ i j, Cong p (value i) (value j) → i=j
  productPeriod : ∀ i j u v,
    Cong (p-1) (exponent i+exponent j) (exponent u+exponent v) →
      Cong p (value i*value j) (value u*value v)

def modulus {I : Type} (S : RuzsaSeed I) : Int := S.p*(S.p-1)

theorem base_sidon {I : Type} (S : RuzsaSeed I) (i j u v : I)
    (h : Cong (modulus S) (S.residue i+S.residue j) (S.residue u+S.residue v)) :
    SamePair i j u v := by
  obtain ⟨hp,he⟩ := congruence_factors h
  have H₁ := cong_trans (cong_symm (cong_add (S.valueCRT i) (S.valueCRT j)))
    (cong_trans hp (cong_add (S.valueCRT u) (S.valueCRT v)))
  have H₂ := cong_trans (cong_symm (cong_add (S.exponentCRT i) (S.exponentCRT j)))
    (cong_trans he (cong_add (S.exponentCRT u) (S.exponentCRT v)))
  rcases same_field_pair S.p _ _ _ _ S.prime H₁ (S.productPeriod i j u v H₂) with h|h
  · exact Or.inl ⟨S.valueInject i u h.1,S.valueInject j v h.2⟩
  · exact Or.inr ⟨S.valueInject i v h.1,S.valueInject j u h.2⟩

/-- Selecting zero or one representative per residue, starting at position 1. -/
def lift {I : Type} (S : RuzsaSeed I) (i : I) (a : Nat) : Int :=
  1+S.residue i+modulus S*a

def ChoiceValid {I : Type} (width : Nat) (c : I → Option Nat) : Prop :=
  ∀ i a, c i=some a → a<width

def Selected {I : Type} (S : RuzsaSeed I) (c : I → Option Nat) (x : Int) : Prop :=
  ∃ i a, c i=some a ∧ x=lift S i a

def IsSidon (A : Int → Prop) : Prop :=
  ∀ x y u v, A x → A y → A u → A v → x+y=u+v → SamePair x y u v

theorem lift_in_range {I : Type} (S : RuzsaSeed I) (i : I) (a width : Nat) (ha : a<width) :
    1≤lift S i a ∧ lift S i a≤modulus S*width := by
  have hp := S.pgt
  have hm : 0<modulus S := Int.mul_pos (by omega) (by omega)
  have h₁ := Int.mul_nonneg (Int.le_of_lt hm) (show 0≤(a:Int) by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left (show (a:Int)+1≤width by omega) (Int.le_of_lt hm)
  rw [Int.mul_add,Int.mul_one] at h₂
  have hr := S.inRange i
  change 0≤S.residue i ∧ S.residue i<modulus S at hr
  unfold lift
  omega

theorem lift_sidon {I : Type} (S : RuzsaSeed I) (c : I → Option Nat) : IsSidon (Selected S c) := by
  intro x y u v hx hy hu hv hsum
  obtain ⟨i,a,hi,rfl⟩ := hx
  obtain ⟨j,b,hj,rfl⟩ := hy
  obtain ⟨k,d,hk,rfl⟩ := hu
  obtain ⟨l,e,hl,rfl⟩ := hv
  have hcong : Cong (modulus S) (S.residue i+S.residue j) (S.residue k+S.residue l) := by
    refine ⟨(d:Int)+e-a-b,?_⟩
    unfold lift at hsum
    grind
  have same : ∀ i j a b, i=j → c i=some a → c j=some b → lift S i a=lift S j b := by
    intro i j a b h h₁ h₂
    subst j
    have he : a=b := Option.some.inj (h₁.symm.trans h₂)
    rw [he]
  rcases base_sidon S i j k l hcong with h|h
  · exact Or.inl ⟨same _ _ _ _ h.1 hi hk,same _ _ _ _ h.2 hj hl⟩
  · exact Or.inr ⟨same _ _ _ _ h.1 hi hl,same _ _ _ _ h.2 hj hk⟩

theorem lifted_value_injective {I : Type} (S : RuzsaSeed I) (i j : I) (a b : Nat)
    (he : lift S i a=lift S j b) : i=j ∧ a=b := by
  have hc : Cong (modulus S) (S.residue i) (S.residue j) := by
    refine ⟨(b:Int)-a,?_⟩
    unfold lift at he
    grind
  have hp := (congruence_factors hc).1
  have hv := cong_trans (cong_symm (S.valueCRT i)) (cong_trans hp (S.valueCRT j))
  have hij := S.valueInject i j hv
  subst j
  have hmul : modulus S*(a:Int)=modulus S*(b:Int) := by unfold lift at he; omega
  have hgt := S.pgt
  have hpos : 0<modulus S := Int.mul_pos (by omega) (by omega)
  have hn : modulus S≠0 := by omega
  have hab := Int.eq_of_mul_eq_mul_left hn hmul
  exact ⟨rfl,by omega⟩

/-- The lifted physical set identifies every choice, including no selection. -/
theorem distinct_choices {I : Type} (S : RuzsaSeed I) (c d : I → Option Nat)
    (h : ∀ x, Selected S c x ↔ Selected S d x) : c=d := by
  funext i
  cases hc : c i with
  | none =>
    cases hd : d i with
    | none => rfl
    | some a =>
      obtain ⟨j,b,hj,he⟩ := (h (lift S i a)).mpr ⟨i,a,hd,rfl⟩
      obtain ⟨h₁,h₂⟩ := lifted_value_injective S i j a b he
      subst j
      rw [hc] at hj
      cases hj
  | some a =>
    obtain ⟨j,b,hj,he⟩ := (h (lift S i a)).mp ⟨i,a,hc,rfl⟩
    obtain ⟨h₁,h₂⟩ := lifted_value_injective S i j a b he
    subst j
    subst b
    exact hj.symm

def optionSet (width : Nat) : List (Option Nat) := none :: (List.range width).map some

def configs (width : Nat) : Nat → List (List (Option Nat))
  | 0 => [[]]
  | b+1 => (optionSet width).flatMap (fun choice => (configs width b).map (choice::·))

def optWeight (activity : Nat) : Option Nat → Nat
  | none => 1
  | some _ => activity

def configWeight (activity : Nat) (xs : List (Option Nat)) : Nat := (xs.map (optWeight activity)).prod

theorem sum_scaling {A : Type} (l : List A) (w : A → Nat) (c : Nat) :
    (l.map (fun a => c*w a)).sum = c*(l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.mul_add]

theorem sum_concat {A B : Type} (l : List A) (f : A → List B) (w : B → Nat) :
    ((l.flatMap f).map w).sum = (l.map (fun x => ((f x).map w).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.map_append,List.sum_append,ih]

theorem sum_const {A : Type} (l : List A) (x : Nat) : (l.map (fun _ => x)).sum=l.length*x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem optionsWeight (a activity : Nat) :
    ((optionSet a).map (optWeight activity)).sum=1+a*activity := by
  simp [optionSet,optWeight,List.map_map,Function.comp_def,sum_const]

/-- Exact finite product underlying the pressure lower bound. The graph
choice injection and modular-Sidon property are checked separately above. -/
theorem weighted_choice_product (a b activity : Nat) :
    ((configs a b).map (configWeight activity)).sum=(1+a*activity)^b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (((optionSet a).flatMap (fun c => (configs a b).map (c::·))).map (configWeight activity)).sum = _
    rw [sum_concat]
    have h (c : Option Nat) :
        (((configs a b).map (c::·)).map (configWeight activity)).sum =
          optWeight activity c*((configs a b).map (configWeight activity)).sum := by
      rw [List.map_map]
      change ((configs a b).map (fun xs => optWeight activity c*configWeight activity xs)).sum = _
      rw [sum_scaling]
    simp only [h, Nat.mul_comm _ (((configs a b).map (configWeight activity)).sum)]
    rw [sum_scaling,optionsWeight,ih,Nat.pow_succ]

theorem optionSet_bound (a j : Nat) (h : some j ∈ optionSet a) : j<a := by
  unfold optionSet at h
  rcases List.mem_cons.mp h with hf|ht
  · cases hf
  · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
    have hej := Option.some.inj he
    subst j
    exact List.mem_range.mp hi

theorem configs_valid (a b : Nat) (xs : List (Option Nat)) (h : xs ∈ configs a b) :
    xs.length=b ∧ ∀ j, some j ∈ xs → j<a := by
  induction b generalizing xs with
  | zero =>
    simp [configs] at h
    subst xs
    simp
  | succ b ih =>
    change xs ∈ (optionSet a).flatMap _ at h
    obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp ht
    have hh := ih ys hy
    constructor
    · simp [hh.1]
    · intro j hj
      rcases List.mem_cons.mp hj with h|h
      · exact optionSet_bound a j (h.symm ▸ hc)
      · exact hh.2 j h

theorem options_nodup (a : Nat) : (optionSet a).Nodup := by
  change List.Pairwise (fun x y => x≠y) (none :: (List.range a).map some)
  rw [List.pairwise_cons,List.pairwise_map]
  constructor
  · intro x hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    intro h
    cases h
  · apply (List.nodup_range (n:=a)).imp
    intro x y hn h
    exact hn (Option.some.inj h)

theorem configs_nodup (a b : Nat) : (configs a b).Nodup := by
  induction b with
  | zero => simp [configs]
  | succ b ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      rw [List.pairwise_map]
      apply ih.imp
      intro u v hn he
      exact hn (List.cons.inj he).2
    · apply (options_nodup a).imp
      intro x y hn u hu v hv he
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      exact hn (List.cons.inj he).1

def configChoice {b : Nat} (xs : List (Option Nat)) (h : xs.length=b) (i : Fin b) : Option Nat :=
  xs[i.val]'(by have := i.isLt; omega)

theorem lifted_config_is_sidon (a b : Nat) (S : RuzsaSeed (Fin b))
    (xs : List (Option Nat)) (hx : xs ∈ configs a b) :
    let c := configChoice xs (configs_valid a b xs hx).1
    IsSidon (Selected S c) ∧ ∀ x, Selected S c x → 1≤x ∧ x≤modulus S*a := by
  dsimp
  refine ⟨lift_sidon S _,?_⟩
  intro x hm
  obtain ⟨i,j,he,rfl⟩ := hm
  have hl := (configs_valid a b xs hx).1
  have hix : i.val<xs.length := by have := i.isLt; omega
  change xs[i.val]'hix=some j at he
  have hj := List.getElem_mem hix
  rw [he] at hj
  exact lift_in_range S i j a ((configs_valid a b xs hx).2 j hj)

theorem lifted_configs_injective (a b : Nat) (S : RuzsaSeed (Fin b))
    (xs ys : List (Option Nat)) (hx : xs ∈ configs a b) (hy : ys ∈ configs a b)
    (h : ∀ x, Selected S (configChoice xs (configs_valid a b xs hx).1) x ↔
      Selected S (configChoice ys (configs_valid a b ys hy).1) x) : xs=ys := by
  have hlx := (configs_valid a b xs hx).1
  have hly := (configs_valid a b ys hy).1
  have hc := distinct_choices S _ _ h
  apply List.ext_getElem (hlx.trans hly.symm)
  intro i hi hj
  have hh := congrFun hc (⟨i,by omega⟩ : Fin b)
  exact hh

theorem weight_is_activity_power (activity : Nat) (xs : List (Option Nat)) :
    configWeight activity xs=activity^((xs.filter Option.isSome).length) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases c <;> simp [configWeight,optWeight,Nat.pow_succ,Nat.mul_comm] at ih ⊢ <;> rw [ih]

/-- The finite lower-bound family, including the support property and its
weighted sum. The separate injectivity theorem identifies no two records. -/
theorem finite_lower_family (a b activity : Nat) (S : RuzsaSeed (Fin b)) :
    (configs a b).Nodup ∧
    (∀ xs (hx : xs ∈ configs a b),
      let c := configChoice xs (configs_valid a b xs hx).1
      IsSidon (Selected S c) ∧ ∀ x, Selected S c x → 1≤x ∧ x≤modulus S*a) ∧
    (((configs a b).map (fun xs => activity^((xs.filter Option.isSome).length))).sum =
      (1+a*activity)^b) := by
  refine ⟨configs_nodup a b, lifted_config_is_sidon a b S,?_⟩
  have he : configWeight activity = (fun xs => activity^((xs.filter Option.isSome).length)) :=
    funext (weight_is_activity_power activity)
  rw [←he]
  exact weighted_choice_product a b activity

#print axioms OSP.WeightedSidonLifts.finite_lower_family
#print axioms OSP.WeightedSidonLifts.lifted_configs_injective
#print axioms OSP.WeightedSidonLifts.lifted_config_is_sidon
#print axioms OSP.WeightedSidonLifts.configs_nodup
#print axioms OSP.WeightedSidonLifts.base_sidon
#print axioms OSP.WeightedSidonLifts.lift_sidon
#print axioms OSP.WeightedSidonLifts.distinct_choices
#print axioms OSP.WeightedSidonLifts.weighted_choice_product

end OSP.WeightedSidonLifts
