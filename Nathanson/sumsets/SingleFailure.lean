import AmbientMaximum

/-!
# A single failed order in a prescribed finite nonempty core

For decreasing families the scalar constraint reduces to one sumset.
If there is any witness, a strictly decreasing witness with exactly one
extra common value exists. No translation of the core is needed.
-/
set_option autoImplicit false
namespace AbelianSpectra.Single
open Scalar Nathanson Auxiliary
universe u v
variable {G : Type u} [AddCommGroup G] {Q : Type v} {C D : Set G} {A : Q → Set G}
    {T : Nat → Set G} {e h d : Nat} {x y : G}

structure Hole (C : Set G) (d : Nat) (x : G) : Prop where
  gap : x∉Sums C d
  absorb : ∀ c∈C, x+c∈Sums C (d+1)

structure Good (C : Set G) (d : Nat) (x : G) : Prop extends Hole C d x where
  twice : x+x∈Sums C (d+d)

def Allowed (C : Set G) (e d : Nat) (x : G) :=
  e • x∈Sums (Extra C d x e ∩ multiples G e) d

theorem allowed_iff :
    Allowed C e d x ↔ (e=d ∧ x∈multiples G e) ∨ e • x∈Sums (Sums C e ∩ multiples G e) d := by
  constructor
  · intro g
    by_cases s : e=d ∧ x∈multiples G e
    · exact .inl s
    right
    apply sum_mono g
    rintro z ⟨p,t⟩
    exact ⟨p.resolve_right fun a => s ⟨a.1,a.2 ▸ t⟩,t⟩
  rintro (⟨rfl,a⟩|g)
  · exact sum_repeat _ ⟨.inr ⟨rfl,rfl⟩,a⟩
  exact sum_mono g fun _ a => ⟨.inl a.1,a.2⟩

theorem allowed_zero (C : Set G) (d : Nat) (x : G) : Allowed C 0 d x := by
  have a : (0:G)∈Extra C d x 0 ∩ multiples G 0 := ⟨.inl (sums_zero _),0,zero_nsmul 0⟩
  unfold Allowed
  rw [zero_nsmul]
  simpa only [nsmul_zero] using sum_repeat d a

theorem Hole.extend (g : Hole C d x) (u : y∈Sums C h) : x+y∈Extra C d x (d+h) := by
  cases h with
  | zero => rw [sum_zero.mp u,add_zero x]; exact .inr ⟨rfl,rfl⟩
  | succ k =>
    obtain ⟨a,t,z,b,rfl⟩ := sum_succ.mp u
    rw [←add_assoc x a z,show d+(k+1)=d+1+k by omega]
    exact .inl (sum_add (g.absorb a t) b)

theorem Good.table (s : C.Finite) (l : 1<d) (g : Good C d x) :
    Exact.Table (Extra C d x) := by
  refine ⟨fun h => ((sums_finite s h).union (Set.finite_singleton x)).subset
    (fun _ t => Or.imp_right And.right t),?_,?_⟩
  · exact fun z => ⟨fun t => sum_zero.mp (t.resolve_right fun v => by have := v.1; omega),
      fun t => .inl (sum_zero.mpr t)⟩
  rintro i j y z (p|⟨rfl,rfl⟩) (r|⟨rfl,rfl⟩)
  · exact .inl (sum_add p r)
  · rw [add_comm y z,Nat.add_comm]
    exact g.toHole.extend p
  · exact g.toHole.extend r
  exact .inl g.twice

theorem Good.realize [Infinite G] (m : Modulus G e) (s : C.Finite) (b : C.Nonempty)
    (l : 1<d) (g : Good C d x) (a : Allowed C e d x) :
    ∃ L : Nat → Set G, Strict L ∧ Common L = Extra C d x ∧
      (⋂ i, L i)=C ∧ SumSpectrum L=Except d := by
  obtain ⟨z,p⟩ := b
  have t : Exact.Ready (Extra C d x) e := by
    refine ⟨g.table s l,⟨_,.inl (sum_repeat e p),z,rfl⟩,?_⟩
    rintro i y (u|⟨rfl,rfl⟩)
    · exact scalar_sum (fun _ v => .inl (sum_repeat _ v)) u
    exact a
  obtain ⟨L,w,v⟩ := t.realize m
  change Common L=Extra C d x at v
  have j : (⋂ i, L i)=C := by rw [←common_one,v,extra_one _ _ l]
  refine ⟨L,w,v,j,Set.ext fun h => ?_⟩
  rw [spectrum_iff j,v]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro u rfl
    exact g.gap (u (.inr ⟨rfl,rfl⟩))
  exact fun r _ a => a.resolve_right fun p => r p.1

theorem Good.chain [Infinite G] (m : Modulus G e) (s : C.Finite) (b : C.Nonempty)
    (l : 1<d) (g : Good C d x) (a : Allowed C e d x) : Except d∈SumHstar C := by
  obtain ⟨L,w,_,p,v⟩ := g.realize m s b l a
  exact ⟨L,as_chain w,p,v⟩

theorem necessary (l : 1<d) (g : (⋂ i, A i)=C)
    (p : SumSpectrum A=Except d) : ∃ x, Good C d x := by
  obtain ⟨w,s,t,c⟩ := required g p
  have a : d∉Except d := fun u => u.2 rfl
  have v := t d (show w d∈Requests C (Except d) w d from .inr ⟨l,a,rfl⟩)
  refine ⟨_,⟨s.outside d l a,?_⟩,?_⟩
  · intro y b
    exact c (d+1) ⟨by omega,by omega⟩ fun i =>
      sum_add (v i) (sum_one.mpr (Set.mem_iInter.mp (g.symm ▸ b) i))
  exact c (d+d) ⟨by omega,by omega⟩ fun i => sum_add (v i) (v i)

theorem find (s : C.Finite) (m : Modulus G e) [Infinite G] (l : 1<d)
    (r : Except d∈SumHstar C) : ∃ x, Good C d x ∧ Allowed C e d x := by
  obtain ⟨w,t,D,_,b,c⟩ := (Scalar.problem_six m s _).mp r
  let U := Requests C (Except d) w
  have g (x : G) (a : x∉Sums C d) (p : Gen U e D d x) : Good C d x := by
    refine ⟨⟨a,?_⟩,c (d+d) ⟨by omega,by omega⟩ (Gen.add p p)⟩
    intro y q
    exact c (d+1) ⟨by omega,by omega⟩ (Gen.add p (.given (.inl ⟨rfl,q⟩)))
  by_cases sub : D⊆Sums C e
  · have a : d∉Except d := fun u => u.2 rfl
    have v : w d∈U d := .inr ⟨l,a,rfl⟩
    refine ⟨_,g _ (t.outside d l a) (Gen.given v),?_⟩
    exact sum_mono (b.2 d _ v) (fun _ z => ⟨.inl (sub z),b.1 z⟩)
  obtain ⟨x,u,i⟩ := Set.not_subset.mp sub
  have eq : e=d := by
    by_cases p : 0<e
    · exact Classical.byContradiction fun n => i (c e ⟨p,n⟩ (Gen.scalar u))
    have a := b.1 u
    rw [show e=0 by omega] at a i
    exact (i (sum_zero.mpr (scalar_zero a))).elim
  subst e
  exact ⟨x,g _ i (Gen.scalar u),sum_repeat _ ⟨.inr ⟨rfl,rfl⟩,b.1 u⟩⟩

theorem chain_iff [Infinite G] (m : Modulus G e) (s : C.Finite) (b : C.Nonempty)
    (l : 1<d) :
    Except d∈SumHstar C ↔ ∃ x, Good C d x ∧ Allowed C e d x :=
  ⟨find s m l,fun ⟨_,g,a⟩ => g.chain m s b l a⟩

#print axioms allowed_iff
#print axioms Good.realize
#print axioms necessary
#print axioms chain_iff
end AbelianSpectra.Single
