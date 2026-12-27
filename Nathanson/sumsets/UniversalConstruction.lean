import AbelianSpectra
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Product spectra from a finite symmetric generating set

A group ball is the set of products of exactly n letters from C.
All generating sets used below contain the identity, so equivalently
the products may have length at most n. We keep the exact convention
in the definitions and relate it to the original product problem.
-/

set_option autoImplicit false
namespace UniversalCore
open ProductIntersections
universe u v

section
variable {G : Type u} [Group G] {C D : Set G} {h k : Nat} {x y : G}

def law (G : Type u) [Group G] : SemigroupOn G :=
  ⟨(· * ·),mul_assoc⟩

def Ball (C : Set G) (h : Nat) : Set G :=
  {x | ∃ L : List G, L.length=h ∧ (∀ z ∈ L, z ∈ C) ∧ L.prod=x}

theorem ball_zero : x ∈ Ball C 0 ↔ x=1 := by
  constructor
  · rintro ⟨L,l,_,rfl⟩
    rw [List.eq_nil_of_length_eq_zero l,List.prod_nil]
  · rintro rfl
    exact ⟨[],rfl,by simp,rfl⟩

theorem ball_one : x ∈ Ball C 1 ↔ x ∈ C := by
  constructor
  · rintro ⟨L,l,p,rfl⟩
    cases L with
    | nil => simp at l
    | cons a L =>
      have q : L=[] := by simpa using l
      subst L
      simpa using p
  · intro p
    exact ⟨[x],rfl,by simpa,by simp⟩

theorem ball_mul (p : x ∈ Ball C h) (q : y ∈ Ball C k) : x*y ∈ Ball C (h+k) := by
  obtain ⟨L,rfl,a,rfl⟩ := p
  obtain ⟨R,rfl,b,rfl⟩ := q
  exact ⟨L++R,List.length_append,fun z u =>
    (List.mem_append.mp u).elim (a z) (b z),List.prod_append⟩

theorem ball_succ : x ∈ Ball C (h+1) ↔ ∃ a ∈ C, ∃ b ∈ Ball C h, a*b=x := by
  constructor
  · rintro ⟨L,l,p,rfl⟩
    cases L with
    | nil => simp at l
    | cons a L =>
      exact ⟨a,p a (by simp),L.prod,
        ⟨L,Nat.succ.inj l,fun z q => p z (List.mem_cons_of_mem a q),rfl⟩,List.prod_cons.symm⟩
  · rintro ⟨a,p,b,q,rfl⟩
    rw [Nat.add_comm]
    exact ball_mul (ball_one.mpr p) q

theorem ball_right : x ∈ Ball C (h+1) ↔ ∃ a ∈ Ball C h, ∃ b ∈ C, a*b=x := by
  constructor
  · rintro ⟨L,l,p,rfl⟩
    induction L using List.reverseRecOn with
    | nil => simp at l
    | append_singleton R a _ =>
      have len : R.length=h := by simpa using l
      exact ⟨R.prod,⟨R,len,fun z q => p z (List.mem_append_left _ q),rfl⟩,
        a,p a (by simp),by simp⟩
  · rintro ⟨a,p,b,q,rfl⟩
    exact ball_mul p (ball_one.mpr q)

theorem ball_mono (sub : C ⊆ D) (p : x ∈ Ball C h) : x ∈ Ball D h := by
  obtain ⟨L,l,v,g⟩ := p
  exact ⟨L,l,fun _ u => sub (v _ u),g⟩

theorem ball_repeat (h : Nat) (p : x ∈ C) : x^h ∈ Ball C h :=
  ⟨List.replicate h x,List.length_replicate,
    fun _ t => (List.mem_replicate.mp t).2.symm ▸ p,List.prod_replicate _ _⟩

theorem identity (u : 1 ∈ C) (h : Nat) : 1 ∈ Ball C h := by
  simpa using ball_repeat h u

theorem pad (u : 1 ∈ C) (p : x ∈ Ball C h) (le : h ≤ k) : x ∈ Ball C k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa only [mul_one] using ball_mul p (identity u t)

def Symmetric (C : Set G) : Prop := ∀ a ∈ C, a⁻¹ ∈ C

theorem inv_ball (s : Symmetric C) (p : x ∈ Ball C h) : x⁻¹ ∈ Ball C h := by
  induction h generalizing x with
  | zero => rw [ball_zero.mp p,inv_one]; exact ball_zero.mpr rfl
  | succ h ih =>
    obtain ⟨a,u,b,v,rfl⟩ := ball_succ.mp p
    rw [mul_inv_rev]
    exact ball_mul (ih v) (ball_one.mpr (s a u))

theorem foldl_eq_mul (a : G) (L : List G) : L.foldl (· * ·) a = a * L.prod := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih => rw [List.foldl_cons,ih,List.prod_cons,mul_assoc]

theorem word_ball (p : 0 < h) :
    Word (law G).op (fun z => z ∈ C) h x ↔ x ∈ Ball C h := by
  constructor
  · rintro ⟨_,l,⟨a,R,rfl,rfl⟩,f⟩
    exact ⟨a::R,l,f,(List.prod_cons.trans (foldl_eq_mul a R).symm)⟩
  · rintro ⟨L,l,f,rfl⟩
    cases L with
    | nil => simp at l; omega
    | cons a R =>
      exact ⟨_,l,⟨a,R,rfl,(foldl_eq_mul a R).trans List.prod_cons.symm⟩,f⟩

def Generates (C : Set G) : Prop := ∀ x, ∃ n, x ∈ Ball C n

/-- For every h ≥ 2 we have a product outside the h-ball. Multiplying by
one generator on either side returns it to the (h+1)-ball. All pairs
of designated products are absorbed as well. -/
structure Traps (C : Set G) (v : Nat → G) : Prop where
  finite : C.Finite
  unit : 1 ∈ C
  symm : Symmetric C
  gap : ∀ h, 2 ≤ h → v h ∉ Ball C h
  left : ∀ h, 2 ≤ h → ∀ c ∈ C, c * v h ∈ Ball C (h+1)
  right : ∀ h, 2 ≤ h → ∀ c ∈ C, v h * c ∈ Ball C (h+1)
  pair : ∀ h k, 2 ≤ h → 2 ≤ k → v h * v k ∈ Ball C (h+k)

variable {v : Nat → G} {X : Nat → Prop}

def Row (C : Set G) (v : Nat → G) (X : Nat → Prop) (n : Nat) : Set G :=
  {x | x ∈ Ball C n ∨ 2 ≤ n ∧ ¬ X n ∧ x=v n}

theorem ordinary_left (t : Traps C v) (p : x ∈ Ball C h) (nz : h ≠ 0)
    (le : 2 ≤ k) : x*v k ∈ Ball C (h+k) := by
  cases h with
  | zero => contradiction
  | succ h =>
    obtain ⟨a,r,c,s,rfl⟩ := ball_right.mp p
    rw [mul_assoc,show h+1+k=h+(k+1) by omega]
    exact ball_mul r (t.left _ le c s)

theorem ordinary_right (t : Traps C v) (le : 2 ≤ h) (p : x ∈ Ball C k)
    (nz : k ≠ 0) : v h*x ∈ Ball C (h+k) := by
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨c,s,a,r,rfl⟩ := ball_succ.mp p
    rw [← mul_assoc,show h+(k+1)=h+1+k by omega]
    exact ball_mul (t.right _ le c s) r

theorem row_mul (t : Traps C v) (p : x ∈ Row C v X h) (q : y ∈ Row C v X k) :
    x*y ∈ Row C v X (h+k) := by
  rcases p with p | ⟨hp,b,rfl⟩
  · rcases q with q | ⟨hk,c,rfl⟩
    · exact .inl (ball_mul p q)
    · by_cases hz : h=0
      · subst h
        rw [ball_zero.mp p,one_mul,Nat.zero_add]
        exact .inr ⟨hk,c,rfl⟩
      · exact .inl (ordinary_left t p hz hk)
  · rcases q with q | ⟨hk,c,rfl⟩
    · by_cases kz : k=0
      · subst k
        rw [ball_zero.mp q,mul_one,Nat.add_zero]
        exact .inr ⟨hp,b,rfl⟩
      · exact .inl (ordinary_right t hp q kz)
    · exact .inl (t.pair h k hp hk)

end

open AbelianSpectra

section

/-! The two congruences remember the total number of letters spent.
No bound on the order requested at a late stage is needed. -/

def height : Nat → ℤ
  | 0 => 4
  | n+1 => (height n)^3

theorem growing (n : Nat) : 4 ≤ height n ∧ height n < height (n+1) := by
  have step : ∀ x : ℤ, 4 ≤ x → x < x^3 := by
    intro x t
    have a : x*4 ≤ x*x := Int.mul_le_mul_of_nonneg_left t (by omega)
    have b : 4 ≤ x*x := by omega
    have c : x*4 ≤ x*(x*x) := Int.mul_le_mul_of_nonneg_left b (by omega)
    rw [show x^3 = x*(x*x) by ring]
    omega
  have low : ∀ i, 4 ≤ height i := by
    intro i
    induction i with
    | zero => exact Int.le_refl _
    | succ i ih => exact Int.le_trans ih (step _ ih).le
  exact ⟨low n,step _ (low n)⟩

theorem height_strict {i j : Nat} (lt : i < j) : height i < height j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j
    · subst i
      exact (growing _).2
    · exact Int.lt_trans (ih (by omega)) (growing j).2

theorem digits (n : Nat) : (2:ℤ)^(n+1) ∣ height n ∧ (3:ℤ)^(n+1) ∣ height n-1 := by
  induction n with
  | zero => exact ⟨⟨2,rfl⟩,⟨1,rfl⟩⟩
  | succ n ih =>
    have d2 : (2:ℤ) ∣ height n := dvd_trans (dvd_pow_self _ (by omega : n+1≠0)) ih.1
    have d3 : (3:ℤ) ∣ height n-1 := dvd_trans (dvd_pow_self _ (by omega : n+1≠0)) ih.2
    have q : (3:ℤ) ∣ (height n)^2+height n+1 := by
      obtain ⟨k,s⟩ := d3
      have v : height n = 3*k+1 := by omega
      refine ⟨3*k*k+3*k+1,?_⟩
      rw [v]
      ring
    rw [height,pow_succ (2:ℤ),pow_succ (3:ℤ)]
    constructor
    · have u : (2:ℤ) ∣ (height n)^2 := dvd_trans d2 (dvd_pow_self _ (by omega : 2≠0))
      have r := mul_dvd_mul ih.1 u
      rwa [show height n * (height n)^2 = (height n)^3 by ring] at r
    · have r := mul_dvd_mul ih.2 q
      rwa [show (height n-1)*((height n)^2+height n+1) = (height n)^3-1 by ring] at r

theorem digits_later {q n : Nat} (le : q ≤ n) :
    (2:ℤ)^q ∣ height n ∧ (3:ℤ)^q ∣ height n-1 :=
  ⟨dvd_trans (pow_dvd_pow _ (by omega : q ≤ n+1)) (digits n).1,
    dvd_trans (pow_dvd_pow _ (by omega : q ≤ n+1)) (digits n).2⟩

theorem small_multiple {p q : ℤ} (n : Nat) (g : (n:ℤ)<p)
    (d : p ∣ q) (u : q.natAbs ≤ n) : q=0 := by
  by_cases a : 0<q
  · have := Int.le_of_dvd a d
    omega
  by_cases b : q<0
  · have := Int.le_of_dvd (show 0 < -q by omega) (dvd_neg.mpr d)
    omega
  omega

theorem power_bounds (n : Nat) : (n:ℤ)<(2:ℤ)^n ∧ (n:ℤ)<(3:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,pow_succ]
    constructor <;> omega

abbrev Marks := ℤ × ℤ

/-- At sufficiently late stages both congruences identify the one possible
ordinary contribution, since the set of such contributions is finite. -/
theorem separate {F : Set Marks} (f : F.Finite) (a b : ℤ) : ∃ q, ∀ n, q ≤ n →
    ∀ u v, (u,v) ∈ F → (2:ℤ)^n ∣ b-v → (3:ℤ)^n ∣ (b-v)-(a-u) → a=u ∧ b=v := by
  induction F, f using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ _ _ _ p => False.elim p⟩
  | @insert x F _ _ ih =>
    obtain ⟨q,g⟩ := ih
    refine ⟨q+(b-x.2).natAbs+((b-x.2)-(a-x.1)).natAbs,?_⟩
    intro n le u v p d m
    rcases p with e | p
    · change (u,v) = x at e
      subst x
      dsimp only at le
      have s := small_multiple n (power_bounds n).1 d (by omega)
      have t := small_multiple n (power_bounds n).2 m (by omega)
      omega
    · exact g n (by omega) u v p d m

end

section
variable {G : Type u} [Group G] {C : Set G} {D : Set Marks} {h k : Nat}
  {z : G × Multiplicative Marks}

abbrev Tagged (G : Type u) := G × Multiplicative Marks

def stamp (g : G) (a b : ℤ) : Tagged G := (g,Multiplicative.ofAdd (a,b))

def first (z : Tagged G) : ℤ := z.2.toAdd.1
def second (z : Tagged G) : ℤ := z.2.toAdd.2

theorem first_mul (x y : Tagged G) : first (x*y) = first x + first y := rfl
theorem second_mul (x y : Tagged G) : second (x*y) = second x + second y := rfl

theorem stamp_mul (a b : G) (u v w t : ℤ) :
    stamp a u v * stamp b w t = stamp (a*b) (u+w) (v+t) := rfl

omit [Group G] in
theorem stamp_eq (x : Tagged G) : stamp x.1 (first x) (second x) = x := rfl

theorem stamp_pow (x : G) (a b : ℤ) (n : Nat) :
    (stamp x a b)^n = stamp (x^n) (n*a) (n*b) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul,zero_mul]; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,ih,stamp_mul,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]

def Core (C : Set G) (D : Set Marks) : Set (Tagged G) :=
  {z | z.1 ∈ C ∧ (first z,second z) ∈ D}

omit [Group G] in
theorem core_finite (f : C.Finite) (d : D.Finite) : (Core C D).Finite := by
  apply (finite_mix (fun g (a : Marks) => stamp g a.1 a.2) f d).subset
  exact fun z p => ⟨z.1,p.1,_,p.2,stamp_eq z⟩

theorem core_symm (s : Symmetric C) (d : ∀ a ∈ D, -a ∈ D) : Symmetric (Core C D) :=
  fun z p => ⟨s z.1 p.1,d _ p.2⟩

theorem core_ball (g : z.1 ∈ Ball C h) (m : (first z,second z) ∈ Sums D h) :
    z ∈ Ball (Core C D) h := by
  induction h generalizing z with
  | zero =>
    have a := ball_zero.mp g
    have b := sum_zero.mp m
    exact ball_zero.mpr (Prod.ext a (congrArg Multiplicative.ofAdd b))
  | succ h ih =>
    obtain ⟨x,p,y,q,t⟩ := ball_succ.mp g
    obtain ⟨⟨u,v⟩,r,⟨a,b⟩,s,e⟩ := sum_succ.mp m
    exact ball_succ.mpr ⟨stamp x u v,⟨p,r⟩,stamp y a b,ih q s,
      Prod.ext t (congrArg Multiplicative.ofAdd e)⟩

end

section
variable {G : Type u} [Group G] {C : Set G} {D : Set Marks}
  {h k q n : Nat} {x y : Tagged G} {v : Nat → G} {X : Nat → Prop}

/-- Each positive auxiliary letter has cost zero. A negative letter is
charged its designated order. A core letter has its usual unit cost. -/
def Certified (C : Set G) (D : Set Marks) (v : Nat → G) (X : Nat → Prop)
    (q h : Nat) (z : Tagged G) :=
  ∃ k : Nat, ∃ a b : ℤ, z.1 ∈ Row C v X k ∧ (a,b) ∈ Sums D h ∧
    first z - a + k = h ∧ (2:ℤ)^q ∣ second z-b ∧
    (3:ℤ)^q ∣ (second z-b)-(first z-a)

theorem cert_mul (t : Traps C v) (p : Certified C D v X q h x)
    (r : Certified C D v X q k y) : Certified C D v X q (h+k) (x*y) := by
  obtain ⟨i,a,b,g,u,mi,m2,m3⟩ := p
  obtain ⟨j,c,d,s,w,nj,n2,n3⟩ := r
  refine ⟨i+j,a+c,b+d,row_mul t g s,sum_add u w,?_,?_,?_⟩
  · rw [first_mul]
    omega
  · rw [second_mul,show second x+second y-(b+d)=(second x-b)+(second y-d) by omega]
    exact dvd_add m2 n2
  · rw [first_mul,second_mul,show second x+second y-(b+d)-(first x+first y-(a+c)) =
      (second x-b-(first x-a))+(second y-d-(first y-c)) by omega]
    exact dvd_add m3 n3

theorem cert_zero (C : Set G) (D : Set Marks) (v : Nat → G) (X : Nat → Prop) (q : Nat) :
    Certified C D v X q 0 1 := by
  refine ⟨0,0,0,.inl (ball_zero.mpr rfl),sums_zero _,?_,?_,?_⟩
  · rfl
  · change (2:ℤ)^q ∣ 0
    exact dvd_zero _
  · change (3:ℤ)^q ∣ 0
    exact dvd_zero _

noncomputable def ticket (v : Nat → G) (n : Nat) : Tagged G :=
  stamp (v (order n)) (1-(order n:ℤ)) ((1-(order n:ℤ))*height n)

def token (G : Type u) [Group G] (n : Nat) : Tagged G :=
  stamp 1 1 (height n)

def Stage (C : Set G) (D : Set Marks) (v : Nat → G) (X : Nat → Prop) (q : Nat) :=
  {x | x ∈ Core C D ∨ ∃ n, q ≤ n ∧
    (x=token G n ∨ (¬ X (order n) ∧ x=ticket v n))}

theorem order_le (n : Nat) : 2 ≤ order n := by unfold order; omega

theorem cert_letter (zero : 0 ∈ D) (p : x ∈ Stage C D v X q) :
    Certified C D v X q 1 x := by
  rcases p with s | ⟨n,le,rfl | ⟨bad,rfl⟩⟩
  · refine ⟨1,first x,second x,.inl (ball_one.mpr s.1),sum_one.mpr s.2,?_,?_,?_⟩
    · omega
    · rw [sub_self]; exact dvd_zero _
    · rw [sub_self,sub_self]; exact dvd_zero _
  · refine ⟨0,0,0,.inl (ball_zero.mpr rfl),sum_one.mpr zero,?_,?_,?_⟩
    · rfl
    · change (2:ℤ)^q ∣ height n - 0
      rw [sub_zero]
      exact (digits_later le).1
    · change (3:ℤ)^q ∣ (height n-0)-(1-0)
      rw [sub_zero,sub_zero]
      exact (digits_later le).2
  · refine ⟨order n,0,0,.inr ⟨order_le n,bad,rfl⟩,sum_one.mpr zero,?_,?_,?_⟩
    · change (1-(order n:ℤ))-0+order n = (1:Nat)
      omega
    · change (2:ℤ)^q ∣ (1-(order n:ℤ))*height n - 0
      rw [sub_zero]
      exact dvd_mul_of_dvd_right (digits_later le).1 _
    · change (3:ℤ)^q ∣ (1-(order n:ℤ))*height n - 0 - (1-(order n:ℤ)-0)
      rw [sub_zero,sub_zero,show (1-(order n:ℤ))*height n-(1-(order n:ℤ)) =
        (1-(order n:ℤ))*(height n-1) by ring]
      exact dvd_mul_of_dvd_right (digits_later le).2 _

theorem cert_word (t : Traps C v) (zero : 0 ∈ D)
    (p : x ∈ Ball (Stage C D v X q) h) : Certified C D v X q h x := by
  induction h generalizing x with
  | zero => rw [ball_zero.mp p]; exact cert_zero _ _ _ _ _
  | succ h ih =>
    obtain ⟨a,u,b,r,rfl⟩ := ball_right.mp p
    exact cert_mul t (ih u) (cert_letter zero r)

theorem cert_persistent (t : Traps C v) (f : D.Finite) (zero : 0 ∈ D)
    (s : ∀ q, x ∈ Ball (Stage C D v X q) h) :
    x.1 ∈ Row C v X h ∧ (first x,second x) ∈ Sums D h := by
  obtain ⟨q,u⟩ := separate (sums_finite f h) (first x) (second x)
  obtain ⟨k,a,b,g,w,c,r,d⟩ := cert_word t zero (s q)
  obtain ⟨a',b'⟩ := u q (Nat.le_refl _) a b w r d
  have eq : k=h := by omega
  exact ⟨eq ▸ g,by rwa [a',b']⟩

end

section
variable {G : Type u} [Group G] {C : Set G} {D : Set Marks}
  {h k q n : Nat} {x : Tagged G} {v : Nat → G} {X : Nat → Prop}

theorem balance (v : Nat → G) (n : Nat) :
    (token G n)^(order n-1) * ticket v n = stamp (v (order n)) 0 0 := by
  have le := order_le n
  have co : ((order n-1:Nat):ℤ) = (order n:ℤ)-1 := by omega
  unfold token ticket
  rw [stamp_pow,stamp_mul,one_pow,one_mul,co]
  congr 1 <;> ring

theorem lower (C : Set G) (D : Set Marks) (v : Nat → G) (le : 2 ≤ h)
    (bad : ¬ X h) (q : Nat) : stamp (v h) 0 0 ∈ Ball (Stage C D v X q) h := by
  obtain ⟨n,qn,s⟩ := scheduled (h-2) q
  have eq : order n=h := by unfold order; omega
  have a : token G n ∈ Stage C D v X q := .inr ⟨n,qn,.inl rfl⟩
  have b : ticket v n ∈ Stage C D v X q := .inr ⟨n,qn,.inr ⟨by rwa [eq],rfl⟩⟩
  have u := ball_mul (ball_repeat (order n-1) a) (ball_one.mpr b)
  rwa [balance v,eq,show h-1+1=h by omega] at u

theorem project (p : x ∈ Ball (Core C D) h) : x.1 ∈ Ball C h := by
  induction h generalizing x with
  | zero => rw [ball_zero.mp p]; exact ball_zero.mpr rfl
  | succ h ih =>
    obtain ⟨a,q,b,r,rfl⟩ := ball_succ.mp p
    exact ball_succ.mpr ⟨_,q.1,_,ih r,rfl⟩

theorem decreasing (C : Set G) (D : Set Marks) (v : Nat → G) (X : Nat → Prop) :
    Decreasing (fun q x => x ∈ Stage C D v X q) := by
  intro i j ij
  rintro x (g | ⟨n,jm,u⟩)
  · exact .inl g
  · exact .inr ⟨n,Nat.le_trans ij jm,u⟩

theorem strict (C : Set G) (v : Nat → G) (X : Nat → Prop)
    (small : ∀ a b, (a,b) ∈ D → b ≤ 1) (q : Nat) :
    ∃ x ∈ Stage C D v X q, x ∉ Stage C D v X (q+1) := by
  refine ⟨token G q,.inr ⟨q,Nat.le_refl _,.inl rfl⟩,?_⟩
  rintro (g | ⟨n,qn,e | ⟨_,e⟩⟩)
  · have u := small 1 (height q) g.2
    have := (growing q).1
    omega
  · have s : height q = height n := congrArg second e
    exact (height_strict qn).ne s
  · have s : (1:ℤ) = 1 - order n := congrArg first e
    have := order_le n
    omega

theorem stage_core (t : Traps C v) (f : D.Finite) (z : 0 ∈ D) (X : Nat → Prop) :
    HasCore (fun q x => x ∈ Stage C D v X q) (fun x => x ∈ Core C D) := by
  intro x
  refine ⟨fun p _ => .inl p,?_⟩
  intro p
  have u : x ∈ Ball (Core C D) 1 := by
    obtain ⟨g,r⟩ := cert_persistent t f z (X:=X) (h:=1) (fun q => ball_one.mpr (p q))
    exact core_ball (g.resolve_right (fun a => by have := a.1; omega)) r
  exact ball_one.mp u

theorem stage_orders (t : Traps C v) (f : D.Finite) (z : 0 ∈ D) (one : X 1)
    (hp : 0 < h) : X h ↔
    ∀ x, (∀ q, x ∈ Ball (Stage C D v X q) h) ↔ x ∈ Ball (Core C D) h := by
  constructor
  · intro good x
    refine ⟨?_,fun a _ => ball_mono (fun _ p => .inl p) a⟩
    intro p
    obtain ⟨g,r⟩ := cert_persistent t f z p
    exact core_ball (g.resolve_right (fun a => a.2.1 good)) r
  · intro v
    apply Classical.byContradiction
    intro bad
    have le : 2 ≤ h := by
      by_cases e : h=1
      · subst h
        exact False.elim (bad one)
      · omega
    exact t.gap h le (project ((v _).mp (lower C D _ le bad)))

/-- Every prescribed set of positive orders containing 1 is attained
by this explicit, strictly decreasing sequence with fixed finite core. -/
theorem strip_realizes (t : Traps C v) (f : D.Finite) (z : 0 ∈ D)
    (small : ∀ a b, (a,b) ∈ D → b ≤ 1) (none : ¬ X 0) (one : X 1) :
    InFamily (law (Tagged G)) (fun x => x ∈ Core C D) X := by
  apply in_family_iff.mpr
  refine ⟨none,fun q x => x ∈ Stage C D v X q,
    ⟨decreasing C D v X,fun q => ⟨q,Nat.le_refl _,strict C v X small q⟩⟩,
    stage_core t f z X,?_⟩
  intro h hp
  rw [stage_orders t f z one hp]
  have a : ∀ x, (∀ q, Word (law (Tagged G)).op
      (fun y => y ∈ Stage C D v X q) h x) ↔ ∀ q, x ∈ Ball (Stage C D v X q) h :=
    fun _ => ⟨fun u q => (word_ball hp).mp (u q),fun u q => (word_ball hp).mpr (u q)⟩
  exact ⟨fun r x => (a x).trans ((r x).trans (word_ball hp).symm),
    fun r x => (a x).symm.trans ((r x).trans (word_ball hp))⟩

end

section

def axes : Set Marks := {0,(1,0),(-1,0),(0,1),(0,-1)}

theorem axes_fin : axes.Finite :=
  ((((Set.finite_singleton _).insert _).insert _).insert _).insert _

theorem axes_zero : 0 ∈ axes := .inl rfl

theorem axes_small : ∀ a b, (a,b) ∈ axes → b ≤ 1 := by
  intro a b p
  simp [axes] at p
  rcases p with p | p | p | p | p
  · omega
  · omega
  · omega
  · omega
  · omega

theorem axes_neg : ∀ z ∈ axes, -z ∈ axes := by
  intro z p
  simp only [axes,Set.mem_insert_iff,Set.mem_singleton_iff] at p
  rcases p with rfl | rfl | rfl | rfl | rfl <;> simp [axes]

theorem horiz (a : ℤ) : ∃ n, (a,0) ∈ Sums axes n := by
  induction a using Int.induction_on with
  | zero => exact ⟨0,sums_zero _⟩
  | succ k ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n+1,sum_add p (sum_one.mpr (by simp [axes] : ((1,0):Marks) ∈ axes))⟩
  | pred k ih =>
    obtain ⟨n,p⟩ := ih
    rw [sub_eq_add_neg]
    exact ⟨n+1,sum_add p (sum_one.mpr (by simp [axes] : ((-1,0):Marks) ∈ axes))⟩

theorem vert (a : ℤ) : ∃ n, (0,a) ∈ Sums axes n := by
  induction a using Int.induction_on with
  | zero => exact ⟨0,sums_zero _⟩
  | succ k ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n+1,sum_add p (sum_one.mpr (by simp [axes] : ((0,1):Marks) ∈ axes))⟩
  | pred k ih =>
    obtain ⟨n,p⟩ := ih
    rw [sub_eq_add_neg]
    exact ⟨n+1,sum_add p (sum_one.mpr (by simp [axes] : ((0,-1):Marks) ∈ axes))⟩

theorem axes_generate (a b : ℤ) : ∃ n, (a,b) ∈ Sums axes n := by
  obtain ⟨i,p⟩ := horiz a
  obtain ⟨j,q⟩ := vert b
  have s : ((a,0):Marks)+(0,b)=(a,b) := Prod.ext (add_zero _) (zero_add _)
  exact ⟨i+j,s ▸ sum_add p q⟩

end

section
variable {G : Type u} [Group G] {C : Set G} {v : Nat → G}
  {X : Nat → Prop} {Q : Type v}

theorem generates_core (g : Generates C) (unit : 1 ∈ C) : Generates (Core C axes) := by
  intro x
  obtain ⟨n,a⟩ := g x.1
  obtain ⟨k,b⟩ := axes_generate (first x) (second x)
  exact ⟨n+k,core_ball (pad unit a (by omega)) (pad_zero axes_zero b (by omega))⟩

def Universal (C : Set G) : Prop :=
  ∀ X : Nat → Prop, InFamily (law G) (fun x => x ∈ C) X ↔ ¬ X 0 ∧ X 1

theorem conditions {A : Q → Family G}
    (r : General.Realizes (law G).op (fun x => x ∈ C) X A) : ¬ X 0 ∧ X 1 := by
  refine ⟨fun u => Nat.lt_irrefl 0 (((r.orders 0).mp u).1),?_⟩
  apply (r.orders _).mpr
  exact ⟨by omega,fun x => ⟨fun p i => Word.one.mpr ((r.core x).mp (Word.one.mp p) i),
    fun p => Word.one.mpr ((r.core _).mpr (fun i => Word.one.mp (p i)))⟩⟩

theorem universal_core (t : Traps C v) : Universal (Core C axes) := by
  intro X
  constructor
  · rintro ⟨A,_,r,s⟩
    exact conditions (C:=Core C axes) (A:=A) ⟨fun _ => (r _).symm,s⟩
  · rintro ⟨zero,one⟩
    exact strip_realizes t axes_fin axes_zero axes_small zero one

theorem universal_indexed (u : Universal C) (f : C.Finite) (inf : General.InfiniteType Q) :
    General.InFamily Q (law G) (fun x => x ∈ C) X ↔ ¬ X 0 ∧ X 1 := by
  constructor
  · rintro ⟨A,_,r⟩
    exact conditions r
  · intro p
    obtain ⟨A,a,r,s⟩ := (u X).mpr p
    have cover : Covered (fun z => z ∈ C) :=
      ⟨fun _ => f.toFinset.toList,fun _ e => ⟨0,Finset.mem_toList.mpr (f.mem_toFinset.mpr e)⟩⟩
    have big : General.InfiniteType Nat := by
      intro F
      obtain ⟨n,_,v⟩ := Set.infinite_univ.exists_notMem_finite (List.finite_toSet F)
      exact ⟨n,True.intro,v⟩
    exact (General.countable_core big inf cover).mp ⟨A,a.2.1,fun z => (r z).symm,s⟩

end

#print axioms universal_core
#print axioms universal_indexed
#print axioms generates_core
#print axioms strip_realizes
#print axioms stage_orders
#print axioms strict
#print axioms cert_persistent
#print axioms row_mul

end UniversalCore
