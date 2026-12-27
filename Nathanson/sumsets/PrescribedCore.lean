import AbelianSpectra
import Mathlib.Data.Set.Finite.Powerset

/-!
# A finite table criterion for a prescribed nonempty finite core in
an infinite abelian group

Here n • x means a scalar multiple of one element, while Sums C n means a
sum of n possibly different elements of C. The distinction is essential
in groups with a finite but nontrivial scalar image.

Main theorem: finite_test. For every fixed nonempty finite core, the
attainable spectra are classified by a finite set of admissible prefixes
and an initial-segment condition on the remaining orders. The cutoff is
uniform in the requested spectrum. The test is conditional on supplying
the cutoff, the scalar data and the shape of the requested infinite tail.
-/

set_option autoImplicit false
namespace AbelianSpectra
universe u
section
variable {G : Type u} [AddCommGroup G] {e i j : Nat}

/-- e is the least positive integer for which e·G is finite, or 0 if none.
Equivalently, e generates the ideal of finite-image integer scalars. -/
structure Modulus (G : Type u) [AddCommGroup G] (e : Nat) : Prop where
  finite : (multiples G e).Finite
  divides : ∀ n, (multiples G n).Finite → e ∣ n

theorem modulus_exists (G : Type u) [AddCommGroup G] : ∃ e, Modulus G e := by
  classical
  by_cases t : ∃ k : Nat, 0 < k ∧ (multiples G k).Finite
  · let e := Nat.find t
    obtain ⟨p,f⟩ := Nat.find_spec t
    refine ⟨e,f,?_⟩
    intro n g
    have small : (multiples G (n%e)).Finite := by
      apply (finite_mix (fun (a b : G) => a-(n/e) • b) g f).subset
      rintro _ ⟨x,rfl⟩
      refine ⟨n • x,⟨x,rfl⟩,e • x,⟨x,rfl⟩,?_⟩
      have s := congrArg (fun i : Nat => i • x) (Nat.mod_add_div n e)
      change (n%e+e*(n/e)) • x = n • x at s
      rw [add_nsmul,mul_nsmul] at s
      exact sub_eq_of_eq_add s.symm
    have z : n%e = 0 := by
      by_cases u : 0 < n%e
      · exact False.elim (Nat.find_min t (Nat.mod_lt n p) ⟨u,small⟩)
      · omega
    exact Nat.dvd_of_mod_eq_zero z
  · refine ⟨0,(Set.finite_singleton 0).subset ?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact zero_nsmul x
    · intro n f
      by_cases p : n=0
      · rw [p]
      · exact False.elim (t ⟨n,by omega,f⟩)

theorem Modulus.regular (m : Modulus G e) : Regular (Kernel G e) := by
  intro n f a
  obtain ⟨k,rfl⟩ := m.divides n (range_transfer m.finite f)
  have z : e • a = 0 := Subtype.ext (a.property : e • (a:G) = 0)
  rw [mul_nsmul,z,nsmul_zero]

theorem Modulus.infinite [Infinite G] (m : Modulus G e) : Infinite (Kernel G e) := by
  apply Classical.byContradiction
  intro h
  have : Finite (Kernel G e) := not_infinite_iff_finite.mp h
  have t : (multiples (Kernel G e) 1).Finite := Set.finite_range _
  have g : (multiples G 1).Finite := range_transfer m.finite t
  apply Set.infinite_univ (α:=G)
  exact g.subset fun x _ => ⟨x,one_nsmul x⟩

theorem Modulus.difference (m : Modulus G e) (le : j ≤ i)
    (p : ∀ x : Kernel G e, i • x = j • x) : ∃ n, i = j+e*n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have f : (multiples (Kernel G e) k).Finite := by
    apply (Set.finite_singleton 0).subset
    rintro _ ⟨x,rfl⟩
    have h := p x
    rw [add_nsmul] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  obtain ⟨n,rfl⟩ := m.divides k (range_transfer m.finite f)
  exact ⟨n,rfl⟩

theorem Modulus.avoid_coset [Infinite G] (m : Modulus G e) {F : Set G}
    (f : F.Finite) (N : Nat) (b : G) :
    ∃ a : G, a ∉ F ∧ e • a = e • b ∧
      ∀ i j : Nat, i ≤ N → j ≤ N → i • a - j • a ∈ F →
        ∀ x : Kernel G e, i • x = j • x := by
  have d := finite_mix (fun i j : Nat => i • b - j • b) (upto_fin N) (upto_fin N)
  have sub := finite_mix (fun x y : G => x-y) f (d.insert b)
  have pre := sub.preimage (f:=fun x : Kernel G e => (x:G))
    (fun _ _ _ _ h => Subtype.ext h)
  have := m.infinite
  obtain ⟨t,u,p⟩ := avoid m.regular pre N
  refine ⟨b+(t:G),?_,?_,?_⟩
  · intro y
    exact u ⟨_,y,b,.inl rfl,add_sub_cancel_left _ _⟩
  · rw [nsmul_add,(t.property : e • (t:G) = 0),add_zero]
  · intro i j ci cj w
    apply p i j ci cj
    refine ⟨_,w,i • b - j • b,.inr ⟨i,ci,j,cj,rfl⟩,?_⟩
    change i • (b+(t:G)) - j • (b+(t:G)) - (i • b - j • b) = i • (t:G) - j • (t:G)
    rw [nsmul_add,nsmul_add]
    abel

end

section
variable {G : Type u} [AddCommGroup G] {T : Nat → Set G} {F : Set G} {x a b z : G}
  {e h i j ℓ : Nat}

def Admissible (T : Nat → Set G) (e h : Nat) (x : G) : Prop :=
  e • x ∈ Sums (T e ∩ multiples G e) h

theorem Table.weighted (t : Table T) (f : x ∈ Sums (T e) h) : x ∈ T (e*h) := by
  induction h generalizing x with
  | zero => rw [Nat.mul_zero,sum_zero.mp f]; exact t.neutral _
  | succ h ih =>
    obtain ⟨y,p,z,q,rfl⟩ := sum_succ.mp f
    rw [Nat.mul_succ,Nat.add_comm]
    exact t.plus _ _ _ _ p (ih q)

/-- If two multiplicities agree on the kernel their difference is a
multiple of e. The excess letters can therefore be absorbed by T. -/
theorem balance (m : Modulus G e) (t : Table T)
    (p : ∀ v : Kernel G e, i • v = j • v) (u : e • a ∈ T e) (v : e • b ∈ T (e*h))
    (r : z ∈ T ℓ) :
    ∃ d k : Nat, ∃ s ∈ T k,
      i • a + (j • b + z) = d • (a+b) + s ∧ (h+1)*d+k = i+(h*j+ℓ) := by
  rcases Nat.le_total i j with ij | ji
  · obtain ⟨n,rfl⟩ := m.difference ij (fun x => (p x).symm)
    refine ⟨i,e*h*n+ℓ,n • (e • b)+z,t.plus _ _ _ _ (t.multiple v n) r,?_,?_⟩
    · rw [add_nsmul,mul_nsmul,nsmul_add]
      ac_rfl
    · rw [Nat.succ_mul,Nat.mul_add,← Nat.mul_assoc h e n,Nat.mul_comm h e]
      omega
  · obtain ⟨n,rfl⟩ := m.difference ji p
    refine ⟨j,e*n+ℓ,n • (e • a)+z,t.plus _ _ _ _ (t.multiple u n) r,?_,?_⟩
    · rw [add_nsmul,mul_nsmul,nsmul_add]
      ac_rfl
    · rw [Nat.succ_mul]
      omega

/-- Split x into h terms with prescribed scalar images. Short sums in F
are whole copies of x together with an already certified residual. -/
theorem modular_split [Infinite G] (m : Modulus G e) (t : Table T)
    (f : F.Finite) (N : Nat) (hp : 0 < h) (g : Admissible T e h x) :
    ∃ P : Set G, P.Finite ∧ x ∈ Sums P h ∧ (2 ≤ h → ∃ a ∈ P, a ∉ F) ∧
      ∀ k ≤ N, ∀ y ∈ F, y ∈ Sums P k →
        ∃ d j : Nat, ∃ z ∈ T j, y = d • x + z ∧ h*d+j=k := by
  induction h generalizing F x with
  | zero => omega
  | succ h ih =>
    by_cases hz : h=0
    · subst h
      refine ⟨{x},Set.finite_singleton _,sum_one.mpr rfl,fun u => by omega,?_⟩
      intro k _ y _ s
      exact ⟨k,0,0,t.neutral _,by rw [sum_singleton s,add_zero],by omega⟩
    obtain ⟨_,⟨u,⟨b,rfl⟩⟩,q,v,y⟩ := sum_succ.mp g
    let mult := fun (s : G) (n : Nat) => n • s
    have k₁ := finite_mix (fun a b : G => a-b) f ((upto_fin N).image (mult x))
    have k₂ := finite_mix (fun a b : G => a-b) k₁ (t.finite N)
    obtain ⟨a,out,ea,dc⟩ := m.avoid_coset (f.union k₂) N b
    have ab : Admissible T e h (x-a) := by
      unfold Admissible
      rw [nsmul_sub,ea,← y,add_sub_cancel_left]
      exact v
    have k₃ := finite_mix (fun s t : G => s-t) f ((upto_fin N).image (mult a))
    obtain ⟨Q,qf,w,_,test⟩ := ih k₃ (by omega) ab
    have d : Q ⊆ {a} ∪ Q := fun _ r => .inr r
    refine ⟨{a} ∪ Q,(Set.finite_singleton _).union qf,
      sum_succ.mpr ⟨a,.inl rfl,x-a,sum_mono w d,add_sub_cancel _ _⟩,
      fun _ => ⟨a,.inl rfl,fun r => out (.inl r)⟩,?_⟩
    intro k bound y yf p
    obtain ⟨i,j,b',c,l,s,bp,cp⟩ := sum_split p
    rw [sum_singleton bp] at s
    have iN : i ≤ N := by omega
    have cf : c ∈ Mix (fun s t : G => s-t) F (mult a '' upto N) :=
      ⟨y,yf,i • a,⟨i,iN,rfl⟩,by rw [← s]; exact add_sub_cancel_left _ _⟩
    obtain ⟨d,ℓ,z,r,mx,mh⟩ := test j (by omega) c cf cp
    rw [mx] at s
    have dN : d ≤ N := by
      have := Nat.le_mul_of_pos_left d (by omega : 0 < h)
      omega
    have eq : y-d • x-z = i • a-d • a := by
      rw [← s,nsmul_sub]
      abel
    have co := dc i d iN dN (.inr
      ⟨y-d • x,⟨y,yf,_,⟨d,dN,rfl⟩,rfl⟩,z,t.raise r (by omega),eq⟩)
    have ua : e • a ∈ T e := ea.symm ▸ u
    have vb := t.weighted (sum_mono ab (Set.inter_subset_left))
    obtain ⟨j',k',z',w',s',l'⟩ := balance m t co ua vb r
    rw [add_sub_cancel] at s'
    exact ⟨j',k',z',w',s.symm.trans s',by omega⟩

end

section
variable {G : Type u} [AddCommGroup G] {T : Nat → Set G} {w : Nat → G}
  {e h : Nat} {X : Nat → Prop}

def Verified (T : Nat → Set G) (e : Nat) (X : Nat → Prop) (h : Nat) : Prop :=
  (X h → Clean T h) ∧ (¬X h → ∃ x ∈ T h, x ∉ Sums (T 1) h ∧ Admissible T e h x)

theorem admissible_zero (t : Table T) (e h : Nat) : Admissible T e h 0 := by
  have z : (0:G) ∈ T e ∩ multiples G e := ⟨t.neutral _,⟨0,nsmul_zero _⟩⟩
  unfold Admissible
  rw [nsmul_zero]
  exact pad_zero z (sums_zero _) (by omega)

theorem modular_packet [Infinite G] (m : Modulus G e) (t : Table T)
    (s : ∀ h, w h ∈ T h ∧ Admissible T e h (w h))
    (n : Nat) {F : Set G} (f : F.Finite) : ∃ P, Packet T w n F P := by
  have h2 : 2 ≤ order n := by unfold order; omega
  obtain ⟨P,p,d,g,k⟩ := modular_split m t (f.union (t.small_window f n)) n
    (by omega : 0 < order n) (s (order n)).2
  obtain ⟨a,b,c⟩ := g h2
  refine ⟨P,p,⟨a,b,fun u => c (.inl u)⟩,d,?_⟩
  intro i le y u v
  obtain ⟨j,ℓ,z,r,rfl,rfl⟩ := k i le y (.inr u) v
  exact t.plus _ _ _ _ (t.multiple (s _).1 j) r

theorem choose_modular [Infinite G] (m : Modulus G e) (t : Table T)
    (s : ∀ h, w h ∈ T h ∧ Admissible T e h (w h)) :
    ∃ F P, Construction T w F P := by
  classical
  let new := fun (n : Nat) (U : Set G) =>
    if f : U.Finite then (modular_packet m t s n f).choose else ∅
  have g : ∀ n U, U.Finite → Packet T w n U (new n U) := by
    intro n U f
    unfold new
    rw [dite_eq_left f]
    exact (modular_packet m t s n f).choose_spec
  let F := accumulate (T 1) new
  have fin : ∀ n, (F n).Finite := by
    intro n
    induction n with
    | zero => exact t.finite 1
    | succ n ih => exact ih.union (g n _ ih).finite
  exact ⟨F,fun n => new n (F n),rfl,fun _ => rfl,fun n => g n _ (fin n)⟩

theorem realize_verified [Infinite G] (m : Modulus G e) (t : Table T)
    (one : X 1) (v : ∀ h, 0 < h → Verified T e X h) : ∃ A, Chain (T 1) X A := by
  have labels : ∀ h, ∃ z ∈ T h, Admissible T e h z ∧ (¬ X h → 0 < h → z ∉ Sums (T 1) h) := by
    intro h
    by_cases a : ¬ X h ∧ 0 < h
    · obtain ⟨z,u,d,r⟩ := (v h a.2).2 a.1
      exact ⟨z,u,r,fun _ _ => d⟩
    · exact ⟨0,t.neutral _,admissible_zero t _ _,fun n p => False.elim (a ⟨n,p⟩)⟩
  let w := fun h => (labels h).choose
  have s : ∀ h, w h ∈ T h ∧ Admissible T e h (w h) :=
    fun h => ⟨(labels h).choose_spec.1,(labels h).choose_spec.2.1⟩
  obtain ⟨F,P,c⟩ := choose_modular m t s
  refine ⟨Tail (T 1) P,c.strict t,?_,?_⟩
  · intro z
    exact ⟨fun p _ => .inl p,fun u => c.upper t (fun q => sum_one.mpr (u q))⟩
  · intro h pos
    constructor
    · intro good z
      exact ⟨fun u => (v h pos).1 good z (c.upper t u),
        fun u _ => sum_mono u (fun _ p => .inl p)⟩
    · intro eq
      apply Classical.byContradiction
      intro bad
      have h2 : 2 ≤ h := by
        by_cases h1 : h=1
        · subst h
          exact False.elim (bad one)
        · omega
      exact (labels h).choose_spec.2.2 bad pos ((eq (w h)).mp (c.lower h2))

end

section
variable {G : Type u} [AddCommGroup G] {T : Nat → Set G} {C : Set G}
  {e N h k : Nat} {b x y : G} {X : Nat → Prop}

structure Cutoff (C : Set G) (e N : Nat) : Prop where
  large : 2 ≤ N
  enough : e ≤ N
  recover : ∀ h, N ≤ h → ∀ x, (∀ c ∈ C, x+c ∈ Sums C (h+1)) → x ∈ Sums C h

theorem cutoff_exists (f : C.Finite) (z : 0 ∈ C) (e : Nat) : ∃ N, Cutoff C e N := by
  let P := fun x => x ∈ C
  have comm : ProductIntersections.Stability.Commute (additive G) P :=
    fun x y _ _ => add_comm x y
  have inj : ProductIntersections.Stability.Cancel (additive G) 0 :=
    fun _ _ t => add_right_cancel t
  have small : ∃ L : List G, ∀ u, u ∈ C → u ∈ L :=
    ⟨f.toFinset.toList,fun _ p => Finset.mem_toList.mpr (f.mem_toFinset.mpr p)⟩
  obtain ⟨n,r⟩ := ProductIntersections.Stability.bounded_holes comm z inj small
  refine ⟨n+e+2,by omega,by omega,?_⟩
  intro h cap x g
  apply Classical.byContradiction
  intro a
  exact r h (by omega) ⟨x,fun w => a ((word_iff (by omega)).mp w),
    fun c p => (word_iff (by omega)).mpr (g c p)⟩

theorem kernel_spare [Infinite G] (m : Modulus G e) (f : C.Finite) (h : Nat) :
    ∃ b : G, e • b = 0 ∧ b ∉ Sums C h := by
  have := m.infinite
  have p := (sums_finite f h).preimage (f:=fun t : Kernel G e => (t:G))
    (fun _ _ _ _ r => Subtype.ext r)
  obtain ⟨b,_,out⟩ := Set.infinite_univ.exists_notMem_finite p
  exact ⟨b,b.property,out⟩

def Alphabet (C : Set G) (e N : Nat) (b : G) : Set G :=
  Sums C N ∪ multiples G e ∪ {b}

theorem alphabet_finite (m : Modulus G e) (f : C.Finite) (N : Nat) (b : G) :
    (Alphabet C e N b).Finite :=
  ((sums_finite f N).union m.finite).union (Set.finite_singleton b)

def InitialTail (X : Nat → Prop) (N : Nat) : Prop :=
  ∀ i j, N ≤ i → i ≤ j → X j → X i

structure Prefix (C : Set G) (e N : Nat) (b : G) (X : Nat → Prop) (T : Nat → Set G) : Prop where
  base : ∀ x, x ∈ T 0 ↔ x=0
  first : T 1 = C
  bounded : ∀ h, h ≤ N → T h ⊆ Sums (Alphabet C e N b) h
  plus : ∀ i j x y, i+j ≤ N → x ∈ T i → y ∈ T j → x+y ∈ T (i+j)
  check : ∀ h, 0 < h → h ≤ N → Verified T e X h

theorem Prefix.sums (p : Prefix C e N b X T) (cap : h ≤ N) (s : x ∈ Sums C h) : x ∈ T h := by
  induction h generalizing x with
  | zero => exact (p.base _).mpr (sum_zero.mp s)
  | succ h ih =>
    obtain ⟨a,u,z,v,rfl⟩ := sum_succ.mp s
    rw [Nat.add_comm]
    exact p.plus 1 h _ _ (by omega) (by rw [p.first]; exact u) (ih (by omega) v)

theorem Prefix.raise (p : Prefix C e N b X T) (z : 0 ∈ C) (cap : h ≤ N)
    (u : x ∈ T h) : x ∈ T N := by
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le cap
  have w : (0:G) ∈ T k := p.sums (by omega) (pad_zero z (sums_zero _) (by omega))
  have t := p.plus h k x 0 (by omega) u w
  rw [← r,add_zero] at t
  exact t

theorem sum_parts (w : x ∈ Sums C (h+k)) :
    ∃ a ∈ Sums C h, ∃ b ∈ Sums C k, a+b=x := by
  induction k generalizing x with
  | zero => exact ⟨x,w,0,sums_zero _,add_zero _⟩
  | succ k ih =>
    obtain ⟨z,u,r,d,rfl⟩ := sum_succ.mp w
    obtain ⟨a,p,b,q,rfl⟩ := ih d
    exact ⟨a,p,z+b,sum_succ.mpr ⟨z,u,b,q,rfl⟩,add_left_comm _ _ _⟩

def Recoverable (C : Set G) (h : Nat) (x : G) : Prop :=
  ∃ k, ∀ y ∈ Sums C k, x+y ∈ Sums C (h+k)

theorem Recoverable.add (p : Recoverable C h x) (q : Recoverable C k y) :
    Recoverable C (h+k) (x+y) := by
  obtain ⟨i,r⟩ := p
  obtain ⟨j,s⟩ := q
  refine ⟨i+j,?_⟩
  intro t w
  obtain ⟨a,u,b,v,rfl⟩ := sum_parts w
  rw [show h+k+(i+j) = h+i+(k+j) by omega,
    show x+y+(a+b) = x+a+(y+b) by ac_rfl]
  exact sum_add (r a u) (s b v)

theorem Recoverable.fill (r : Recoverable C h x) (c : Cutoff C e N) (hn : N ≤ h) :
    x ∈ Sums C h := by
  obtain ⟨k,p⟩ := r
  induction k generalizing x h with
  | zero =>
    have t := p 0 (sums_zero _)
    simpa only [Nat.add_zero,add_zero] using t
  | succ k ih =>
    apply c.recover h hn x
    intro a u
    apply ih (by omega)
    intro y v
    rw [add_assoc x a y,show h+1+k = h+(k+1) by omega]
    exact p _ (sum_succ.mpr ⟨a,u,y,v,rfl⟩)

theorem Prefix.recoverable (p : Prefix C e N b X T) (c : Cutoff C e N) (g : X N)
    (cap : h ≤ N) (u : x ∈ T h) : Recoverable C h x := by
  have clean := (p.check N (by have := c.large; omega) (Nat.le_refl N)).1 g
  unfold Clean at clean
  rw [p.first] at clean
  refine ⟨N-h,?_⟩
  intro a d
  rw [show h+(N-h)=N by omega]
  apply clean
  have t := p.plus h (N-h) x a (by omega) u (p.sums (by omega) d)
  rwa [show h+(N-h)=N by omega] at t

end

section
variable {G : Type u} [AddCommGroup G] {T : Nat → Set G} {C : Set G}
  {e N h k : Nat} {b x y : G} {X : Nat → Prop} {w : Nat → G}

open Classical in
noncomputable def Prolong (T : Nat → Set G) (N : Nat) (X : Nat → Prop)
    (w : Nat → G) (h : Nat) : Set G :=
  if h ≤ N then T h
  else if X h then Sums (T 1) h
  else Sums (T N ∪ w '' upto h) h

theorem low (hN : h ≤ N) : Prolong T N X w h = T h := by
  rw [Prolong,ite_eq_left hN]

theorem high_yes (hN : N < h) (g : X h) : Prolong T N X w h = Sums (T 1) h := by
  rw [Prolong,ite_eq_right (by omega),ite_eq_left g]

theorem high_no (hN : N < h) (g : ¬ X h) :
    Prolong T N X w h = Sums (T N ∪ w '' upto h) h := by
  rw [Prolong,ite_eq_right (by omega),ite_eq_right g]

theorem Prefix.prolong_bound (p : Prefix C e N b X T) (z : 0 ∈ C) (c : Cutoff C e N)
    (hk : h ≤ k) (r : x ∈ Prolong T N X w h) :
    x ∈ Sums (T N ∪ w '' upto k) h := by
  have one : 1 ≤ N := by have := c.large; omega
  have zero : 0 ∈ T 1 := by rw [p.first]; exact z
  have o : 0 ∈ T N ∪ w '' upto k := .inl (p.raise z one zero)
  by_cases hN : h ≤ N
  · rw [low hN] at r
    by_cases v : h = 0
    · subst h
      exact sum_zero.mpr ((p.base _).mp r)
    · exact pad_zero o (sum_one.mpr (.inl (p.raise z hN r))) (by omega)
  · by_cases a : X h
    · rw [high_yes (by omega) a] at r
      exact sum_mono r (fun _ s => .inl (p.raise z one s))
    · rw [high_no (by omega) a] at r
      apply sum_mono r
      rintro z (u | ⟨j,e,rfl⟩)
      · exact .inl u
      · exact .inr ⟨j,Nat.le_trans e hk,rfl⟩

theorem Prefix.prolong_ready (p : Prefix C e N b X T) (c : Cutoff C e N)
    (tail : InitialTail X N) (nk : N ≤ k) (hk : h ≤ k) (good : X k)
    (r : x ∈ Prolong T N X w h) : Recoverable C h x := by
  by_cases hN : h ≤ N
  · rw [low hN] at r
    exact p.recoverable c (tail N k (Nat.le_refl _) nk good) hN r
  · rw [high_yes (by omega) (tail h k (by omega) hk good),p.first] at r
    exact ⟨0,fun _ u => sum_add r u⟩

theorem Prefix.prolong_table (p : Prefix C e N b X T) (c : Cutoff C e N)
    (z : 0 ∈ C) (f : C.Finite) (m : Modulus G e) (tail : InitialTail X N) (w : Nat → G) :
    Table (Prolong T N X w) := by
  have one : 1 ≤ N := by have := c.large; omega
  have sub : ∀ i, i ≤ N → (T i).Finite := fun i cap =>
    (sums_finite (alphabet_finite m f N b) i).subset (p.bounded i cap)
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    by_cases hN : h ≤ N
    · rw [low hN]; exact sub h hN
    · by_cases a : X h
      · rw [high_yes (by omega) a,p.first]
        exact sums_finite f h
      · rw [high_no (by omega) a]
        exact sums_finite ((sub N (Nat.le_refl _)).union ((upto_fin h).image w)) h
  · intro x
    rw [low (Nat.zero_le _)]
    exact p.base _
  · rw [low one,p.first]
    exact z
  · intro i j x y u v
    by_cases a : i+j ≤ N
    · rw [low a]
      rw [low (by omega)] at u
      rw [low (by omega)] at v
      exact p.plus _ _ _ _ a u v
    · by_cases g : X (i+j)
      · rw [high_yes (by omega) g,p.first]
        have r := p.prolong_ready c tail (by omega) (by omega) g u
        have s := p.prolong_ready c tail (by omega) (by omega) g v
        exact (r.add s).fill c (by omega)
      · rw [high_no (by omega) g]
        exact sum_add (p.prolong_bound z c (by omega) u) (p.prolong_bound z c (by omega) v)

theorem Prefix.prolong_verified (p : Prefix C e N b X T) (c : Cutoff C e N)
    (t : Table (Prolong T N X w)) (g : ∀ n, e • w n = 0 ∧ w n ∉ Sums C n)
    (h : Nat) (pos : 0 < h) : Verified (Prolong T N X w) e X h := by
  have one : 1 ≤ N := by have := c.large; omega
  by_cases hn : h ≤ N
  · unfold Verified Clean Admissible
    rw [low hn,low one,low c.enough]
    exact p.check h pos hn
  · refine ⟨?_,?_⟩
    · intro a x r
      rw [high_yes (by omega) a] at r
      rw [low one]
      exact r
    · intro a
      refine ⟨w h,?_,?_,?_⟩
      · rw [high_no (by omega) a]
        have z : 0 ∈ T N := by
          have u := t.neutral N
          rwa [low (Nat.le_refl _)] at u
        exact pad_zero (.inl z) (sum_one.mpr (.inr ⟨h,Nat.le_refl _,rfl⟩)) pos
      · rw [low one,p.first]
        exact (g h).2
      · have u := admissible_zero t e h
        unfold Admissible at u ⊢
        rw [(g h).1]
        rwa [nsmul_zero] at u

theorem Prefix.realize [Infinite G] (p : Prefix C e N b X T) (c : Cutoff C e N)
    (z : 0 ∈ C) (f : C.Finite) (m : Modulus G e) (tail : InitialTail X N) (one : X 1) :
    ∃ A, Chain C X A := by
  let w := fun h => (kernel_spare m f h).choose
  have g := fun h => (kernel_spare m f h).choose_spec
  have t := p.prolong_table c z f m tail w
  obtain ⟨A,a⟩ := realize_verified m t one (p.prolong_verified c t g)
  rw [low (by have := c.large; omega),p.first] at a
  exact ⟨A,a⟩

end

section
variable {G : Type u} [AddCommGroup G] {A : Nat → Set G} {C : Set G}
  {e N h k : Nat} {b x y : G} {X : Nat → Prop}

def Persistent (A : Nat → Set G) (h : Nat) : Set G :=
  {x | ∀ q, x ∈ Sums (A q) h}

structure Evidence (C : Set G) (X : Nat → Prop) (A : Nat → Set G) : Prop where
  decreasing : ∀ i j, i ≤ j → A j ⊆ A i
  core : ∀ z, z ∈ C ↔ ∀ n, z ∈ A n
  orders : ∀ h, 0 < h → (X h ↔ ∀ z, z ∈ Persistent A h ↔ z ∈ Sums C h)

theorem evidence_of_original (a : ProductIntersections.InFamily (additive G)
    (fun z => z ∈ C) X) :
    ¬ X 0 ∧ X 1 ∧ ∃ A, Evidence C X A := by
  obtain ⟨z,B,⟨d,_⟩,core,s⟩ := ProductIntersections.in_family_iff.mp a
  let A := fun q => {x | B q x}
  refine ⟨z,?_,A,d,core,?_⟩
  · apply (s 1 (by omega)).mpr
    intro x
    exact ⟨fun u => ProductIntersections.Word.one.mpr ((core _).mpr
      fun q => ProductIntersections.Word.one.mp (u q)),
      fun p q => ProductIntersections.Word.one.mpr ((core _).mp (ProductIntersections.Word.one.mp p) q)⟩
  · intro h hp
    have all : ∀ x, (∀ q, ProductIntersections.Word (additive G).op (B q) h x) ↔
        x ∈ Persistent A h :=
      fun x => ⟨fun p q => (word_iff hp).mp (p q),fun p q => (word_iff hp).mpr (p q)⟩
    rw [s h hp]
    exact ⟨fun v x => (all x).symm.trans ((v x).trans (word_iff hp)),
      fun v x => (all x).trans ((v x).trans (word_iff hp).symm)⟩

theorem Evidence.lift (a : Evidence C X A) (s : x ∈ Sums C h) : x ∈ Persistent A h :=
  fun q => sum_mono s (fun z u => (a.core z).mp u q)

theorem Evidence.bad (a : Evidence C X A) (p : 0 < h) (d : ¬ X h) :
    ∃ x ∈ Persistent A h, x ∉ Sums C h := by
  apply Classical.byContradiction
  intro f
  apply d
  apply (a.orders h p).mpr
  exact fun x => ⟨fun s => Classical.byContradiction (fun r => f ⟨x,s,r⟩),
    fun u => a.lift u⟩

theorem Evidence.initial (a : Evidence C X A) (c : Cutoff C e N) : InitialTail X N := by
  intro i j cap le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact id
  | succ d ih =>
    intro s
    apply ih (by omega)
    apply (a.orders (i+d) (by have := c.large; omega)).mpr
    intro z
    refine ⟨?_,fun q => a.lift q⟩
    intro p
    apply c.recover _ (by omega)
    intro y u
    apply ((a.orders _ (by omega)).mp s _).mp
    exact fun q => sum_add (h:=i+d) (k:=1) (p q) (sum_one.mpr ((a.core _).mp u q))

/-- The scalar image e·G is finite. At a common sufficiently late step,
every surviving letter has its scalar multiple in the persistent e-th row. -/
theorem Evidence.residues (a : Evidence C X A) (m : Modulus G e) :
    ∃ q, ∀ z ∈ A q, e • z ∈ Persistent A e := by
  let B := fun q z => z ∈ Sums (A q) e
  let R := fun z => z ∈ Persistent A e
  have d : ProductIntersections.Decreasing B :=
    fun i j le _ t => sum_mono t (a.decreasing i j le)
  have r : ProductIntersections.HasCore B R := fun _ => Iff.rfl
  obtain ⟨q,u⟩ := d.avoid r m.finite.toFinset.toList
  refine ⟨q,?_⟩
  intro z p
  exact u (e • z) (Finset.mem_toList.mpr (m.finite.mem_toFinset.mpr ⟨z,rfl⟩)) (sum_repeat e p)

theorem scalar_sum {U V : Set G} (g : ∀ z ∈ U, e • z ∈ V) (s : x ∈ Sums U h) :
    e • x ∈ Sums (V ∩ multiples G e) h := by
  induction h generalizing x with
  | zero => rw [sum_zero.mp s,nsmul_zero]; exact sums_zero _
  | succ h ih =>
    obtain ⟨z,p,b,q,rfl⟩ := sum_succ.mp s
    rw [nsmul_add]
    exact sum_succ.mpr ⟨_,⟨g z p,⟨z,rfl⟩⟩,_,ih q,rfl⟩

def Later (X : Nat → Prop) (N h : Nat) : Prop :=
  ∃ j, h ≤ j ∧ j ≤ N ∧ X j

/-- Compress all witnesses into a fixed finite alphabet. Where no later
successful order is tested, the whole finite alphabet may be used. -/
def Compress (A : Nat → Set G) (Z : Set G) (N : Nat) (X : Nat → Prop) (h : Nat) : Set G :=
  {x | x ∈ Sums Z h ∧ (Later X N h → x ∈ Persistent A h)}

theorem compressed_plus {Z : Set G}
    (p : x ∈ Compress A Z N X h) (q : y ∈ Compress A Z N X k) :
    x+y ∈ Compress A Z N X (h+k) := by
  refine ⟨sum_add p.1 q.1,?_⟩
  rintro ⟨j,le,cap,g⟩ n
  exact sum_add (p.2 ⟨j,by omega,cap,g⟩ n) (q.2 ⟨j,by omega,cap,g⟩ n)

theorem compressed_zero {Z : Set G} :
    ∀ z, z ∈ Compress A Z N X 0 ↔ z = 0 := by
  intro z
  exact ⟨fun p => sum_zero.mp p.1,
    fun e => ⟨sum_zero.mpr e,fun _ _ => sum_zero.mpr e⟩⟩

theorem Evidence.threshold_prefix (a : Evidence C X A) (c : Cutoff C e N) (z : 0 ∈ C)
    (m : Modulus G e) (one : X 1) (eb : e • b = 0) (out : b ∉ Sums C N) :
    ∃ T, Prefix C e N b X T := by
  let Z := Alphabet C e N b
  let T := Compress A Z N X
  have cn : 1 ≤ N := by have := c.large; omega
  have sub : C ⊆ Z := fun _ p => .inl (.inl (pad_zero z (sum_one.mpr p) cn))
  have zero : 0 ∈ Z := sub z
  have ordinary : ∀ h, Sums C h ⊆ T h :=
    fun _ _ s => ⟨sum_mono s sub,fun _ => a.lift s⟩
  have core : T 1 = C := by
    apply Set.ext
    intro x
    exact ⟨fun p => sum_one.mp (((a.orders 1 (by omega)).mp one x).mp
      (p.2 ⟨1,Nat.le_refl _,cn,one⟩)),fun u => ordinary 1 (sum_one.mpr u)⟩
  obtain ⟨q,u⟩ := a.residues m
  have tr : ∀ x ∈ A q, e • x ∈ T e := by
    intro x p
    refine ⟨?_,fun _ => u x p⟩
    by_cases ez : e=0
    · subst e
      rw [zero_nsmul]
      exact sums_zero _
    · exact pad_zero zero (sum_one.mpr (.inl (.inr ⟨x,rfl⟩))) (by omega)
  refine ⟨T,compressed_zero,core,fun _ _ _ p => p.1,
    fun _ _ _ _ _ p r => compressed_plus p r,?_⟩
  intro h pos hn
  refine ⟨?_,?_⟩
  · intro good x p
    rw [core]
    exact ((a.orders h pos).mp good x).mp (p.2 ⟨h,Nat.le_refl _,hn,good⟩)
  · intro bad
    by_cases l : Later X N h
    · obtain ⟨x,p,n⟩ := a.bad pos bad
      obtain ⟨j,hj,jn,s⟩ := l
      have xj : x ∈ Sums C j := ((a.orders j (by omega)).mp s x).mp
        (fun k => pad_zero ((a.core _).mp z k) (p k) hj)
      have xZ : x ∈ Z := .inl (.inl (pad_zero z xj jn))
      exact ⟨x,⟨pad_zero zero (sum_one.mpr xZ) pos,fun _ => p⟩,
        by rw [core]; exact n,scalar_sum tr (p q)⟩
    · refine ⟨b,⟨pad_zero zero (sum_one.mpr (.inr rfl)) pos,
        fun w => False.elim (l w)⟩,?_,?_⟩
      · rw [core]
        exact fun s => out (pad_zero z s hn)
      · unfold Admissible
        rw [eb]
        have tz : 0 ∈ T e := ordinary e (pad_zero z (sums_zero _) (by omega))
        exact pad_zero ⟨tz,⟨0,nsmul_zero _⟩⟩ (sums_zero _) (by omega)

end

section
variable {G : Type u} [AddCommGroup G] {A : Nat → Set G} {C : Set G}
  {e N h : Nat} {a b x : G} {X : Nat → Prop}

def Shift (C : Set G) (t : G) : Set G := {x | x-t ∈ C}

theorem shift_finite (f : C.Finite) (t : G) : (Shift C t).Finite :=
  (f.image (fun x => x+t)).subset (fun z p => ⟨z-t,p,sub_add_cancel _ _⟩)

theorem center (aC : a ∈ C) : 0 ∈ Shift C (-a) := by
  change 0 - -a ∈ C
  rw [sub_neg_eq_add,zero_add]
  exact aC

theorem undo (C : Set G) (t : G) : Shift (Shift C (-t)) t = C := by
  apply Set.ext
  intro z
  change z-t- -t ∈ C ↔ z ∈ C
  rw [sub_neg_eq_add,sub_add_cancel]

theorem shift_sum (t : G) : x ∈ Sums (Shift C t) h ↔ x-h • t ∈ Sums C h := by
  induction h generalizing x with
  | zero => rw [zero_nsmul,sub_zero,sum_zero,sum_zero]
  | succ h ih =>
    rw [succ_nsmul]
    constructor
    · intro u
      obtain ⟨y,p,z,r,rfl⟩ := sum_succ.mp u
      exact sum_succ.mpr ⟨y-t,p,z-h • t,ih.mp r,by abel⟩
    · intro u
      obtain ⟨y,p,z,r,s⟩ := sum_succ.mp u
      have yp : y+t ∈ Shift C t := by
        change y+t-t ∈ C
        rw [add_sub_cancel_right]
        exact p
      have zp : z+h • t ∈ Sums (Shift C t) h := by
        apply ih.mpr
        rw [add_sub_cancel_right]
        exact r
      apply sum_succ.mpr
      refine ⟨_,yp,_,zp,?_⟩
      calc
        _ = y+z+(h • t+t) := by ac_rfl
        _ = x := by rw [s,sub_add_cancel]

theorem shifted_orders (t : G) (p : X h ↔
    ∀ z, (∀ n, z ∈ Sums (A n) h) ↔ z ∈ Sums C h) :
    X h ↔ ∀ z, (∀ n, z ∈ Sums (Shift (A n) t) h) ↔ z ∈ Sums (Shift C t) h := by
  simp only [shift_sum]
  rw [p]
  refine ⟨fun g z => g _,?_⟩
  intro g z
  have q := g (z+h • t)
  rw [add_sub_cancel_right] at q
  exact q

theorem Evidence.shift (r : Evidence C X A) (t : G) :
    Evidence (Shift C t) X (fun n => Shift (A n) t) :=
  ⟨fun i j e _ p => r.decreasing i j e p,fun x => r.core (x-t),
    fun h p => shifted_orders t (r.orders h p)⟩

theorem Chain.shift (r : Chain C X A) (t : G) :
    Chain (Shift C t) X (fun n => Shift (A n) t) := by
  refine ⟨?_,fun x => r.core (x-t),fun h p => shifted_orders t (r.orders h p)⟩
  intro q
  obtain ⟨d,z,u,v⟩ := r.strict q
  refine ⟨fun _ b => d b,z+t,?_,?_⟩
  · change z+t-t ∈ A q
    rwa [add_sub_cancel_right]
  · change z+t-t ∉ A (q+1)
    rwa [add_sub_cancel_right]

theorem prescribed_iff [Infinite G] (f : C.Finite) (aC : a ∈ C) (m : Modulus G e)
    (c : Cutoff (Shift C (-a)) e N) (eb : e • b = 0) (out : b ∉ Sums (Shift C (-a)) N) :
    ProductIntersections.InFamily (additive G) (fun z => z ∈ C) X ↔
      ¬ X 0 ∧ X 1 ∧ InitialTail X N ∧ ∃ T, Prefix (Shift C (-a)) e N b X T := by
  constructor
  · intro u
    obtain ⟨zero,one,A,r⟩ := evidence_of_original u
    have q := r.shift (-a)
    exact ⟨zero,one,q.initial c,q.threshold_prefix c (center aC) m one eb out⟩
  · rintro ⟨zero,one,tail,T,p⟩
    obtain ⟨A,r⟩ := p.realize c (center aC) (shift_finite f _) m tail one
    have g := r.shift a
    rw [undo] at g
    exact g.original zero

end

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {e N : Nat}
  {b : G} {X Y : Nat → Prop} {T U : Nat → Set G}

theorem Prefix.congr (p : Prefix C e N b X T) (c : Cutoff C e N)
    (eq : ∀ h, h ≤ N → T h = U h) (xy : ∀ h, h ≤ N → (X h ↔ Y h)) :
    Prefix C e N b Y U := by
  have one := eq 1 (by have := c.large; omega)
  refine ⟨?_,one.symm.trans p.first,?_,?_,?_⟩
  · intro z
    rw [← eq 0 (Nat.zero_le N)]
    exact p.base _
  · intro h cap
    rw [← eq h cap]
    exact p.bounded _ cap
  · intro i j x y cap
    rw [← eq i (by omega),← eq j (by omega),← eq (i+j) cap]
    exact p.plus _ _ _ _ cap
  · intro h pos cap
    unfold Verified Clean Admissible
    rw [← xy h cap,← eq h cap,← one,← eq e c.enough]
    exact p.check h pos cap

/-- Each finite table is coded as a subset of a fixed finite rectangle.
A row at an untested order is harmless and can be taken to be empty. -/
def Codes (C : Set G) (e N : Nat) (b : G) : Set (Set (Nat × G)) :=
  Set.powerset (Mix Prod.mk (upto N) (Sums (Alphabet C e N b) N))

def Rows (W : Set (Nat × G)) (h : Nat) : Set G := {x | (h,x) ∈ W}

def Patterns (C : Set G) (e N : Nat) (b : G) : Set (Set Nat) :=
  {Y | Y ⊆ upto N ∧ ∃ W ∈ Codes C e N b, Prefix C e N b (fun h => h ∈ Y) (Rows W)}

theorem codes_finite (m : Modulus G e) (f : C.Finite) (N : Nat) (b : G) :
    (Codes C e N b).Finite :=
  (finite_mix Prod.mk (upto_fin N) (sums_finite (alphabet_finite m f N b) N)).powerset

theorem patterns_finite (C : Set G) (e N : Nat) (b : G) : (Patterns C e N b).Finite :=
  (upto_fin N).powerset.subset (fun _ p => p.1)

theorem pattern_iff (c : Cutoff C e N) (z : 0 ∈ C) (b : G) (Y : Set Nat) :
    Y ∩ upto N ∈ Patterns C e N b ↔ ∃ T, Prefix C e N b (fun h => h ∈ Y) T := by
  constructor
  · rintro ⟨_,W,_,p⟩
    exact ⟨Rows W,p.congr c (fun _ _ => rfl) (fun _ u => ⟨And.left,fun t => ⟨t,u⟩⟩)⟩
  · rintro ⟨T,p⟩
    let W : Set (Nat × G) := {t | t.1 ≤ N ∧ t.2 ∈ T t.1}
    have eq : ∀ h, h ≤ N → T h = Rows W h := by
      intro h cap
      exact Set.ext fun _ => ⟨fun u => ⟨cap,u⟩,And.right⟩
    refine ⟨Set.inter_subset_right,W,?_,
      p.congr c eq (fun _ u => ⟨fun t => ⟨t,u⟩,And.left⟩)⟩
    have az : 0 ∈ Alphabet C e N b := .inl (.inl (pad_zero z (sums_zero _) (by omega)))
    change W ⊆ Mix Prod.mk (upto N) (Sums (Alphabet C e N b) N)
    rintro ⟨h,x⟩ ⟨cap,t⟩
    exact ⟨h,cap,x,pad_zero az (p.bounded h cap t) cap,rfl⟩

/-- For each prescribed nonempty finite C, a single choice of the parameters
works for every requested set of positive orders. The tail condition must
be supplied separately. All prefix choices range over a finite set. -/
theorem finite_test [Infinite G] (f : C.Finite) (nonempty : C.Nonempty) :
    ∃ a ∈ C, ∃ e N : Nat, ∃ b : G,
      Modulus G e ∧ Cutoff (Shift C (-a)) e N ∧ e • b = 0 ∧
      b ∉ Sums (Shift C (-a)) N ∧ (Codes (Shift C (-a)) e N b).Finite ∧
      (Patterns (Shift C (-a)) e N b).Finite ∧
      ∀ Y : Set Nat, ProductIntersections.InFamily (additive G)
        (fun z => z ∈ C) (fun h => h ∈ Y) ↔
        0 ∉ Y ∧ 1 ∈ Y ∧ InitialTail (fun h => h ∈ Y) N ∧
        Y ∩ upto N ∈ Patterns (Shift C (-a)) e N b := by
  obtain ⟨a,r⟩ := nonempty
  obtain ⟨e,m⟩ := modulus_exists G
  have sf := shift_finite f (-a)
  obtain ⟨N,c⟩ := cutoff_exists sf (center r) e
  obtain ⟨b,g,u⟩ := kernel_spare m sf N
  refine ⟨a,r,e,N,b,m,c,g,u,codes_finite m sf _ _,patterns_finite _ _ _ _,?_⟩
  intro Y
  rw [pattern_iff c (center r) b Y]
  exact prescribed_iff f r m c g u

end

#print axioms finite_test
#print axioms prescribed_iff
#print axioms modulus_exists
#print axioms modular_split
#print axioms realize_verified
#print axioms cutoff_exists
#print axioms Prefix.realize
#print axioms Evidence.threshold_prefix
#print axioms pattern_iff

end AbelianSpectra
