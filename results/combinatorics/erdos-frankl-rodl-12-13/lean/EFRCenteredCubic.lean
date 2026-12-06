/- OpenSmallProblems: erdos-frankl-rodl-12-13, Section 1, centered cubic.
   The next-coordinate relation is supplied as an explicit hypothesis, as in
   Kong–Shangguan–Wang, arXiv:2611.05261v2, Appendix A, Lemma A.4. -/
namespace OSP.EFR

def evalSum {E : Type} (w : E → Int) (f : E → Int) : List E → Int
  | [] => 0
  | e :: es => w e * f e + evalSum w f es

private theorem eval_ext {E : Type} (w f g : E → Int) (es : List E)
    (H : ∀ e ∈ es, f e = g e) : evalSum w f es = evalSum w g es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [evalSum]
    rw [H e (by simp), ih (fun j hj => H j (by simp [hj]))]

private theorem eval_add {E : Type} (w f g : E → Int) (es : List E) :
    evalSum w (fun e => f e + g e) es = evalSum w f es + evalSum w g es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [evalSum, ih, Int.mul_add]; omega

private theorem eval_mul {E : Type} (w f : E → Int) (c : Int) (es : List E) :
    evalSum w (fun e => c * f e) es = c * evalSum w f es := by
  induction es with
  | nil => simp [evalSum]
  | cons e es ih => simp only [evalSum, ih, Int.mul_add]; congr 1; ac_rfl

private theorem eval_sub {E : Type} (w f g : E → Int) (es : List E) :
    evalSum w (fun e => f e - g e) es = evalSum w f es - evalSum w g es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [evalSum, ih, Int.mul_sub]; omega

/-- Zero vertex loads imply annihilation of every function of that vertex.
Here v labels the incident vertex in one of the three parts. -/
theorem vertex_balance_annihilates {E V : Type} [DecidableEq V]
    (es : List E) (w : E → Int) (v : E → V)
    (h : ∀ a, evalSum w (fun e => if v e = a then 1 else 0) es = 0)
    (f : V → Int) : evalSum w (fun e => f (v e)) es = 0 := by
  have zeroEval : ∀ L : List E, evalSum w (fun _ => 0) L = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons e ls ih => simp [evalSum, ih]
  have decompose : ∀ (l : List V) (g : V → Int),
      (∀ e ∈ es, g (v e) = 0 ∨ v e ∈ l) → evalSum w (fun e => g (v e)) es = 0 := by
    intro l
    induction l with
    | nil =>
      intro g hg
      rw [eval_ext w _ (fun _ => 0) es (by intro e he; simpa using hg e he)]
      exact zeroEval es
    | cons a l ih =>
      intro g hg
      let ind : E → Int := fun e => if v e = a then 1 else 0
      let g' : V → Int := fun x => if x = a then 0 else g x
      have hh : evalSum w (fun e => g' (v e)) es = 0 := by
        apply ih
        intro e he
        have h0 := hg e he
        by_cases hv : v e = a
        · exact Or.inl (by simp [g', hv])
        · rcases h0 with h0 | h0
          · exact Or.inl (by simp [g', hv, h0])
          · exact Or.inr ((List.mem_cons.mp h0).resolve_left hv)
      rw [eval_ext w _ (fun e => g a * ind e + g' (v e)) es]
      · rw [eval_add, eval_mul, h a, hh]; simp
      · intro e _
        by_cases hv : v e = a <;> simp [ind,g',hv]
  exact decompose (es.map v) f (fun e he => Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩))

private theorem cubic_id (x y : Int) :
    (x+y)*(x+y)*(x+y) - (y-x)*(y-x)*(y-x) - 2*(x*x*x) = 6*(x*(y*y)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [show x*(y*(y*6)) = 6*(x*(y*y)) by ac_rfl,
    show x*(x*(x*2)) = 2*(x*(x*x)) by ac_rfl]
  omega

private theorem quadratic_id (x y : Int) :
    (y-x)*(y-x) = 2*(x*x) + 2*(y*y) - (x+y)*(x+y) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  simp only [Int.mul_assoc, Int.mul_comm]
  rw [show x*(x*2) = 2*(x*x) by ac_rfl, show y*(y*2) = 2*(y*y) by ac_rfl]
  omega

private theorem translate_id (x c : Int) :
    (x-c)*(x-c)*(x-c) = x*x*x - (3*c)*(x*x) + (3*c*c)*x - c*c*c := by
  simp only [Int.mul_sub, Int.sub_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [show x*(x*(c*3)) = 3*(x*(x*c)) by ac_rfl,
    show x*(c*(c*3)) = 3*(x*(c*c)) by ac_rfl]
  omega

def balanced {E : Type} (p : Int) (es : List E) (w : E → Int) (x : E → Int) : Prop :=
  ∀ f : Int → Int, p ∣ evalSum w (fun e => f (x e)) es

/-- Vertices balanced mod p imply annihilation mod p of functions of a part.
The exact loading statement is sufficient even if several labels coincide. -/
theorem balance_of_exact_vertex_loads {E V : Type} [DecidableEq V]
    (es : List E) (w : E → Int) (v : E → V) (x : V → Int) (p : Int)
    (h : ∀ a, evalSum w (fun e => if v e = a then 1 else 0) es = 0) :
    balanced p es w (fun e => x (v e)) := by
  intro f
  rw [vertex_balance_annihilates es w v h (fun a => f (x a))]
  exact Int.dvd_zero _

private theorem dvd_mul_scalar {p t : Int} (h : p ∣ t) (c : Int) : p ∣ c*t := by
  obtain ⟨k,hk⟩ := h
  refine ⟨c*k, ?_⟩
  rw [hk]; ac_rfl

theorem vertex_balance_annihilates_mod {E V : Type} [DecidableEq V]
    (p : Int) (es : List E) (w : E → Int) (v : E → V)
    (h : ∀ a, p ∣ evalSum w (fun e => if v e = a then 1 else 0) es)
    (f : V → Int) : p ∣ evalSum w (fun e => f (v e)) es := by
  have zeroEval : ∀ L : List E, evalSum w (fun _ => 0) L = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons e ls ih => simp [evalSum, ih]
  have decompose : ∀ (l : List V) (g : V → Int),
      (∀ e ∈ es, g (v e) = 0 ∨ v e ∈ l) → p ∣ evalSum w (fun e => g (v e)) es := by
    intro l
    induction l with
    | nil =>
      intro g hg
      rw [eval_ext w _ (fun _ => 0) es (by intro e he; simpa using hg e he)]
      rw [zeroEval es]
      exact Int.dvd_zero p
    | cons a l ih =>
      intro g hg
      let ind : E → Int := fun e => if v e = a then 1 else 0
      let g' : V → Int := fun x => if x = a then 0 else g x
      have hh : p ∣ evalSum w (fun e => g' (v e)) es := by
        apply ih
        intro e he
        have h0 := hg e he
        by_cases hv : v e = a
        · exact Or.inl (by simp [g', hv])
        · rcases h0 with h0 | h0
          · exact Or.inl (by simp [g', hv, h0])
          · exact Or.inr ((List.mem_cons.mp h0).resolve_left hv)
      rw [eval_ext w _ (fun e => g a * ind e + g' (v e)) es]
      · rw [eval_add, eval_mul]
        exact Int.dvd_add (dvd_mul_scalar (h a) _) hh
      · intro e _
        by_cases hv : v e = a <;> simp [ind,g',hv]
  exact decompose (es.map v) f (fun e he => Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩))

private theorem eval_mod_congr {E : Type} {p : Int} (es : List E) (w f g : E → Int)
    (h : ∀ e ∈ es, p ∣ f e - g e) : p ∣ evalSum w f es - evalSum w g es := by
  rw [← eval_sub]
  induction es with
  | nil => exact Int.dvd_zero p
  | cons e ls ih =>
    rw [evalSum]
    exact Int.dvd_add (dvd_mul_scalar (h e (by simp)) _) (ih (fun j hj => h j (by simp [hj])))

private theorem pow2diff (a b : Int) : a*a - b*b = (a+b)*(a-b) := by
  simp only [Int.mul_sub, Int.add_mul]
  rw [Int.mul_comm b a]
  omega

private theorem pow3diff (a b : Int) : a*a*a - b*b*b = (a*a+a*b+b*b)*(a-b) := by
  simp only [Int.mul_sub, Int.add_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

private theorem pows_mod {p a b : Int} (h : p ∣ a-b) :
    (p ∣ a*a-b*b) ∧ (p ∣ a*a*a-b*b*b) := by
  rw [pow2diff, pow3diff]
  exact ⟨dvd_mul_scalar h _, dvd_mul_scalar h _⟩

/-- Section 1 of our EFR extension: the next-coordinate relation plus balanced
vertex loads implies the cubic test on the differences after any common shift.
Integers are arbitrary representatives of residues mod p.
No cancellation by a scalar is required. -/
theorem centered_cubic {E : Type} (p : Int) (es : List E) (w x y z : E → Int)
    (hz : ∀ e ∈ es, p ∣ (x e + y e) - z e)
    (hx : balanced p es w x) (hy : balanced p es w y) (hzz : balanced p es w z)
    (hnext : p ∣ evalSum w (fun e => x e*(y e*y e)) es)
    (c : Int) :
    p ∣ evalSum w (fun e => (y e-x e-c)*(y e-x e-c)*(y e-x e-c)) es := by
  let r : E → Int := fun e => y e-x e
  let zz : E → Int := fun e => x e + y e
  have hz2 : p ∣ evalSum w (fun e => zz e*zz e) es := by
    have hh := eval_mod_congr es w (fun e => zz e*zz e) (fun e => z e*z e)
      (fun e hm => (pows_mod (hz e hm)).1)
    have hg := Int.dvd_add hh (hzz fun a => a*a)
    simpa using hg
  have hz3 : p ∣ evalSum w (fun e => zz e*zz e*zz e) es := by
    have hh := eval_mod_congr es w (fun e => zz e*zz e*zz e) (fun e => z e*z e*z e)
      (fun e hm => (pows_mod (hz e hm)).2)
    have hg := Int.dvd_add hh (hzz fun a => a*a*a)
    simpa using hg
  have h0 := hx (fun _ => 1)
  have h1 : p ∣ evalSum w r es := by
    change p ∣ evalSum w (fun e => y e-x e) es
    rw [eval_sub]
    exact Int.dvd_sub (hy id) (hx id)
  have h2 : p ∣ evalSum w (fun e => r e*r e) es := by
    rw [eval_ext w _ (fun e => (2*(x e*x e)+2*(y e*y e))-zz e*zz e) es (by
      intro e _; exact quadratic_id (x e) (y e))]
    rw [eval_sub, eval_add, eval_mul, eval_mul]
    exact Int.dvd_sub (Int.dvd_add (dvd_mul_scalar (hx fun a => a*a) 2)
      (dvd_mul_scalar (hy fun a => a*a) 2)) hz2
  have h3 : p ∣ evalSum w (fun e => r e*r e*r e) es := by
    have he : ∀ e ∈ es, r e*r e*r e =
        ((zz e*zz e*zz e)-2*(x e*x e*x e))-6*(x e*(y e*y e)) := by
      intro e _
      have hi := cubic_id (x e) (y e)
      unfold r zz
      omega
    rw [eval_ext w _ _ es he, eval_sub, eval_sub, eval_mul, eval_mul]
    exact Int.dvd_sub (Int.dvd_sub hz3
      (dvd_mul_scalar (hx fun a => a*a*a) 2)) (dvd_mul_scalar hnext 6)
  have hc0 : p ∣ evalSum w (fun _ => c*c*c) es := by
    have he := eval_mul w (fun _ => 1) (c*c*c) es
    simp only [Int.mul_one] at he
    rw [he]
    exact dvd_mul_scalar h0 _
  change p ∣ evalSum w (fun e => (r e-c)*(r e-c)*(r e-c)) es
  rw [eval_ext w _ _ es (fun e _ => translate_id (r e) c), eval_sub, eval_add, eval_sub,
    eval_mul, eval_mul]
  exact Int.dvd_sub (Int.dvd_add (Int.dvd_sub h3 (dvd_mul_scalar h2 _))
    (dvd_mul_scalar h1 _)) hc0

end OSP.EFR
#print axioms OSP.EFR.vertex_balance_annihilates
#print axioms OSP.EFR.centered_cubic

namespace OSP.EFR

/-- Direct two-coordinate formulation of the reduction.  The three vertex
load assumptions are modular incidence conditions on the SAME list of edges.
The only combinatorial/geometry input is the two scalar congruences supplied
by the first-varying-coordinate reduction (KSW arXiv:2611.05261v2, Lemma A.4).
This conclusion is valid at every modulus, before any finite-field factor test. -/
theorem centered_cubic_of_two_coordinates {E X Y Z : Type}
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (p c : Int) (es : List E) (w : E → Int)
    (vx : E → X) (vy : E → Y) (vz : E → Z)
    (x x' : X → Int) (y y' : Y → Int) (z z' : Z → Int)
    (hx : ∀ a, p ∣ evalSum w (fun e => if vx e = a then 1 else 0) es)
    (hy : ∀ a, p ∣ evalSum w (fun e => if vy e = a then 1 else 0) es)
    (hz : ∀ a, p ∣ evalSum w (fun e => if vz e = a then 1 else 0) es)
    (scalar : ∀ e ∈ es, p ∣ x (vx e) + y (vy e) - z (vz e))
    (nextScalar : ∀ e ∈ es, p ∣
      (x' (vx e) + y' (vy e) + x (vx e)*(y (vy e)*y (vy e))) - z' (vz e)) :
    p ∣ evalSum w (fun e => (y (vy e)-x (vx e)-c)*(y (vy e)-x (vx e)-c)*
      (y (vy e)-x (vx e)-c)) es := by
  have hbx := vertex_balance_annihilates_mod p es w vx hx
  have hby := vertex_balance_annihilates_mod p es w vy hy
  have hbz := vertex_balance_annihilates_mod p es w vz hz
  have hh := eval_mod_congr es w _ _ nextScalar
  rw [eval_add, eval_add] at hh
  have htot := Int.dvd_add hh (hbz z')
  have hlin := Int.dvd_add (hbx x') (hby y')
  have hnext := Int.dvd_sub htot hlin
  have hs : p ∣ evalSum w (fun e => x (vx e)*(y (vy e)*y (vy e))) es := by
    have he : evalSum w (fun e => x' (vx e)) es + evalSum w (fun e => y' (vy e)) es +
        evalSum w (fun e => x (vx e)*(y (vy e)*y (vy e))) es -
        evalSum w (fun e => z' (vz e)) es + evalSum w (fun e => z' (vz e)) es -
        (evalSum w (fun e => x' (vx e)) es + evalSum w (fun e => y' (vy e)) es) =
        evalSum w (fun e => x (vx e)*(y (vy e)*y (vy e))) es := by omega
    rw [← he]
    exact hnext
  exact centered_cubic p es w (fun e => x (vx e)) (fun e => y (vy e)) (fun e => z (vz e))
    scalar (fun f => hbx (fun a => f (x a))) (fun f => hby (fun a => f (y a)))
    (fun f => hbz (fun a => f (z a))) hs c

end OSP.EFR
#print axioms OSP.EFR.vertex_balance_annihilates_mod
#print axioms OSP.EFR.centered_cubic_of_two_coordinates
