import SingleFailure

/-!
# Cofinite spectra as finite lists of exceptional sums

A defect (h,x) says that the common row at order h contains x outside
hC. Two local closure checks suffice for additivity. For decreasing
families one further check on the defects at order e is necessary and
sufficient. Empty cores are allowed in the structural lemmas.
-/
set_option autoImplicit false
namespace AbelianSpectra.Defects
open Scalar Nathanson
universe u v
variable {G : Type u} [AddCommGroup G] {Q : Type v}
    {C : Set G} {E : Set (Nat × G)} {F : Set Nat} {e h k : Nat} {x y : G}
    {T : Nat → Set G} {A : Q → Set G}

def layer (C : Set G) (E : Set (Nat × G)) (h : Nat) :=
  {x | x∈Sums C h ∨ (h,x)∈E}

def excluded (F : Set Nat) := {h | 0<h ∧ h∉F}

structure Closed (C : Set G) (E : Set (Nat × G)) : Prop where
  finite : E.Finite
  high : ∀ h x, (h,x)∈E → 1<h
  missing : ∀ h x, (h,x)∈E → x∉Sums C h
  step : ∀ h x, (h,x)∈E → ∀ c∈C, x+c∈layer C E (h+1)
  join : ∀ h x, (h,x)∈E → ∀ k y, (k,y)∈E → x+y∈layer C E (h+k)

def Compatible (C : Set G) (E : Set (Nat × G)) (e : Nat) :=
  ∀ h x, (h,x)∈E → e • x∈Sums (layer C E e ∩ multiples G e) h

theorem Closed.first (r : Closed C E) : layer C E 1=C := by
  ext z
  exact ⟨fun a => sum_one.mp (a.resolve_right (fun u => Nat.lt_irrefl 1 (r.high _ _ u))),
    fun b => .inl (sum_one.mpr b)⟩

theorem Closed.sums (r : Closed C E) (p : x∈layer C E h) (q : y∈Sums C k) :
    x+y∈layer C E (h+k) := by
  induction k generalizing h x y with
  | zero => rwa [sum_zero.mp q,add_zero x,Nat.add_zero]
  | succ k ih =>
    obtain ⟨a,g,b,u,rfl⟩ := sum_succ.mp q
    rw [←add_assoc x a b,show h+(k+1)=h+1+k by omega]
    exact ih (p.elim (fun v => .inl (sum_add v (sum_one.mpr g))) (fun v => r.step h x v _ g)) u

theorem Closed.table (r : Closed C E) (s : C.Finite) : Exact.Table (layer C E) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    apply ((sums_finite s i).union (r.finite.image Prod.snd)).subset
    exact fun x t => t.imp_right fun a => ⟨(i,x),a,rfl⟩
  · exact fun z => ⟨fun t => sum_zero.mp (t.resolve_right fun p => by have := r.high _ _ p; omega),
      fun g => .inl (sum_zero.mpr g)⟩
  intro i j x y p q
  rcases q with a|a
  · exact r.sums p a
  rcases p with b|b
  · rw [add_comm x y,Nat.add_comm]
    exact r.sums (.inr a) b
  exact r.join i x b j y a

theorem Closed.ready (r : Closed C E) (s : C.Finite) (b : C.Nonempty) (a : Compatible C E e) :
    Exact.Ready (layer C E) e := by
  obtain ⟨z,t⟩ := b
  refine ⟨r.table s,⟨_,.inl (sum_repeat _ t),z,rfl⟩,?_⟩
  rintro h x (u|u)
  · exact scalar_sum (fun _ v => .inl (sum_repeat _ v)) u
  exact a _ _ u

theorem compatible_zero (C : Set G) (E : Set (Nat × G)) : Compatible C E 0 := by
  intro h x _
  have a : (0:G)∈layer C E 0 ∩ multiples G 0 := ⟨.inl (sums_zero _),0,zero_nsmul 0⟩
  rw [zero_nsmul]
  simpa only [nsmul_zero] using sum_repeat h a

theorem Closed.read (r : Closed C E) (a : Common A=layer C E) :
    (⋂ q, A q)=C ∧ SumSpectrum A=excluded (Prod.fst '' E) := by
  have c : (⋂ q, A q)=C := by rw [←common_one,a,r.first]
  refine ⟨c,Set.ext fun j => ?_⟩
  rw [spectrum_iff c,a]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro s ⟨⟨k,x⟩,t,rfl⟩
    exact r.missing k x t (s (.inr t))
  exact fun t x p => p.resolve_right fun u => t ⟨(j,x),u,rfl⟩

theorem Closed.realize [Infinite G] (r : Closed C E) (m : Modulus G e)
    (s : C.Finite) (b : C.Nonempty) (a : Compatible C E e) :
    ∃ L : Nat → Set G, Strict L ∧ Common L=layer C E ∧
      (⋂ q,L q)=C ∧ SumSpectrum L=excluded (Prod.fst '' E) := by
  obtain ⟨L,d,g⟩ := (r.ready s b a).realize m
  exact ⟨L,d,g,r.read g⟩

def holes (C : Set G) (T : Nat → Set G) :=
  {a : Nat × G | a.2∈T a.1 ∧ a.2∉Sums C a.1}

theorem extract {w : Nat → G} (f : F.Finite) (l : ∀ i∈F, 1< i)
    (p : Choice C (excluded F) w) (b : ∀ i, Requests C (excluded F) w i ⊆ T i)
    (g : Scalar.Clean C (excluded F) T) (s : Exact.Table T) :
    Closed C (holes C T) ∧ Prod.fst '' holes C T=F ∧ layer C (holes C T)=T := by
  have old : C⊆T 1 := fun _ a => b 1 (.inl ⟨rfl,a⟩)
  have sub (i : Nat) : Sums C i⊆T i := fun _ a => s.sums (sum_mono a old)
  have eq : layer C (holes C T)=T := by
    funext i
    exact Set.ext fun x => ⟨fun a => a.elim (fun r => sub _ r) And.left,
      fun r => or_iff_not_imp_left.mpr fun u => ⟨r,u⟩⟩
  have pos {h : Nat} {x : G} (a : (h,x)∈holes C T) : h∈F := by
    by_contra t
    by_cases o : 0<h
    · exact a.2 (g h ⟨o,t⟩ a.1)
    obtain rfl : h=0 := by omega
    exact a.2 (sum_zero.mpr ((s.base x).mp a.1))
  refine ⟨⟨?_,fun i x a => l i (pos a),fun _ _ a => a.2,?_,?_⟩,?_,eq⟩
  · apply (finite_mix Prod.mk f (f.biUnion fun i _ => s.finite i)).subset
    rintro ⟨i,x⟩ a
    exact ⟨i,pos a,x,Set.mem_biUnion (pos a) a.1,rfl⟩
  · intro i x u c a
    rw [eq]
    exact s.plus _ _ _ _ u.1 (old a)
  · intro i x u j y a
    rw [eq]
    exact s.plus _ _ _ _ u.1 a.1
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i,x⟩,t,rfl⟩
    exact pos t
  intro i t
  have n : i∉excluded F := fun a => a.2 t
  exact ⟨(i,w i),⟨b i (.inr ⟨l i t,n,rfl⟩),p.outside i (l i t) n⟩,rfl⟩

theorem chain_iff [Infinite G] (m : Modulus G e) (s : C.Finite)
    (t : C.Nonempty) (f : F.Finite) (l : ∀ i∈F, 1< i) :
    excluded F∈SumHstar C ↔ ∃ E, Closed C E ∧ Prod.fst '' E=F ∧ Compatible C E e := by
  constructor
  · intro v
    obtain ⟨w,p,D,u,d,c⟩ := (Scalar.problem_six m s _).mp v
    have a := ready m (requests_input s _ _) d u
    obtain ⟨r,g,h⟩ := extract f l p (fun _ _ x => Gen.given x) c a.tab
    refine ⟨_,r,g,?_⟩
    intro i x b
    rw [h]
    exact a.check _ _ b.1
  rintro ⟨E,r,rfl,b⟩
  obtain ⟨L,j,_,y⟩ := r.realize m s t b
  exact ⟨L,as_chain j,y⟩

theorem indexed_iff [Infinite G] (Q : Type v) [Infinite Q] (m : Modulus G e)
    (s : C.Finite) (f : F.Finite) (l : ∀ i∈F, 1< i) :
    excluded F∈SumH Q C ↔ ∃ E, Closed C E ∧ Prod.fst '' E=F ∧
      Forced e (layer C E)=layer C E := by
  constructor
  · intro v
    obtain ⟨w,p,c⟩ := (Scalar.problem_two Q m s _).mp v
    have k := requests_input s (excluded F) w
    obtain ⟨r,g,h⟩ := extract f l p (given_forced e) c (forced_table m k)
    exact ⟨_,r,g,by rw [h,idempotent m k]⟩
  rintro ⟨E,r,rfl,b⟩
  have g := r.table s
  obtain ⟨L,j,d⟩ := (indexed_rows Q m ⟨g.finite,fun x => (g.base x).mp⟩).mpr b
  exact ⟨L,j,r.read d⟩

#print axioms Closed.realize
#print axioms extract
#print axioms chain_iff
#print axioms indexed_iff
end AbelianSpectra.Defects
