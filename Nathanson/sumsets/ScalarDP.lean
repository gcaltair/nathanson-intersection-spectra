import ScalarFull

/-!
# Finite evaluation of the scalar tests

For each positive degree only earlier rows are used. In both questions
it suffices to use the antichain of inclusion-minimal feasible subsets of eG.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
universe u
variable {G : Type u} [AddCommGroup G] {C D D' : Set G}
    {Y : Set Nat} {e h N : Nat} {w : Nat → G}
    {U : Nat → Set G} {x : G}

def Step (e : Nat) (U : Nat → Set G) (D : Set G) (T : Nat → Set G) (h : Nat) : Set G :=
  {x | x∈U h ∨ (h=e ∧ x∈D) ∨ ∃ (i j : Nat) (y z : G), 0<i ∧ 0<j ∧ i+j=h ∧
    y∈T i ∧ z∈T j ∧ y+z=x}

theorem recurrence (m : Modulus G e) (p : Input U) (d : D⊆multiples G e) (l : 0<h) :
    Rows e U D h = Step e U D (Rows e U D) h := by
  have t := Gen.table m p d
  ext x
  constructor
  · intro r
    change Gen _ _ _ _ _ at r
    induction r with
    | zero => omega
    | given s => exact .inl s
    | scalar s => exact .inr (.inl ⟨rfl,s⟩)
    | @add i j y z a b ia ib =>
      by_cases u : 0<i
      · by_cases v : 0<j
        · exact .inr (.inr ⟨i,j,y,z,u,v,rfl,a,b,rfl⟩)
        have g : j=0 := by omega
        subst j
        rw [(t.base _).mp b,add_zero y,Nat.add_zero]
        exact ia u
      have g : i=0 := by omega
      subst i
      rw [(t.base _).mp a,zero_add z,Nat.zero_add]
      exact ib (by omega)
  rintro (a|⟨rfl,b⟩|⟨i,j,y,z,_,_,rfl,a,b,rfl⟩)
  · exact Gen.given a
  · exact Gen.scalar b
  exact Gen.add a b

theorem unique_prefix (m : Modulus G e) (p : Input U) (d : D⊆multiples G e)
    {T : Nat → Set G} (base : T 0 = {0})
    (s : ∀ j, 0<j → j≤N → T j = Step e U D T j) (l : h≤N) :
    T h = Rows e U D h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases q : 0<h
    · rw [s h q l,recurrence m p d q]
      ext x
      apply or_congr_right
      apply or_congr_right
      apply exists_congr
      intro i
      apply exists_congr
      intro j
      apply exists_congr
      intro y
      apply exists_congr
      intro z
      apply and_congr_right
      intro a
      apply and_congr_right
      intro b
      apply and_congr_right
      intro c
      rw [ih i (by omega) (by omega),ih j (by omega) (by omega)]
    rw [show h=0 by omega,base]
    exact Set.ext fun x => ((Gen.table m p d).base x).symm

theorem bounded_fits (b : Y⊆upto N) :
    Fits e (Seed C Y w) D ↔ D⊆multiples G e ∧
      ∀ h, h≤N → ∀ x∈Seed C Y w h, e • x∈Sums D h := by
  refine ⟨fun a => ⟨a.1,fun k _ => a.2 k⟩,fun a => ⟨a.1,?_⟩⟩
  intro h x s
  obtain ⟨k,t,l⟩ := s.1
  exact a.2 h (l.trans (b t)) x s

def MinimalFits (e : Nat) (U : Nat → Set G) : Set (Set G) :=
  {D | Fits e U D ∧ ∀ D', Fits e U D' → D'⊆D → D⊆D'}

theorem minimal_finite (m : Modulus G e) (U : Nat → Set G) : (MinimalFits e U).Finite :=
  m.finite.powerset.subset (fun _ t => t.1.1)

theorem minimal_refine (m : Modulus G e) (d : Fits e U D) :
    ∃ B∈MinimalFits e U, B⊆D := by
  let P : Set (Set G) := {B | Fits e U B ∧ B⊆D}
  have f : P.Finite := m.finite.powerset.subset (fun _ t => t.1.1)
  obtain ⟨B,t⟩ := Set.Finite.exists_minimalFor id P f ⟨D,d,Set.Subset.rfl⟩
  exact ⟨B,⟨t.1.1,fun _ a i => t.2 ⟨a,Set.Subset.trans i t.1.2⟩ i⟩,t.1.2⟩

theorem Gen.enlarge (r : Gen U e D h x) (s : D⊆D') : Gen U e D' h x := by
  induction r with
  | zero => exact .zero
  | given a => exact .given a
  | scalar a => exact .scalar (s a)
  | add _ _ a b => exact .add a b

theorem forced_minimal (m : Modulus G e) :
    x∈Forced e U h ↔ ∀ D∈MinimalFits e U, x∈Rows e U D h := by
  refine ⟨fun g D t => g D t.1,?_⟩
  intro g D t
  obtain ⟨B,v,a⟩ := minimal_refine m t
  exact Gen.enlarge (g B v) a

theorem chain_minimal (z : 0∈C) (m : Modulus G e) :
    ChainTest C e N Y ↔ ∃ w ∈ Picks C Y N, ∃ D∈MinimalFits e (Seed C Y w),
      D⊆Indexed.Span C ∧ Clean C Y (Rows e (Seed C Y w) D) := by
  rw [chain_reduced z]
  constructor
  · rintro ⟨w,p,D,i,_,t,c⟩
    obtain ⟨B,v,a⟩ := minimal_refine m t
    exact ⟨w,p,B,v,Set.Subset.trans a i,fun h l _ r => c h l (Gen.enlarge r a)⟩
  rintro ⟨w,p,D,i,g,c⟩
  have l : 0∈Seed C Y w 1 := ⟨⟨1,p.2.1,le_rfl⟩,.inl ⟨rfl,z⟩⟩
  exact ⟨w,p,D,g,⟨_,sum_one.mp (i.1.2 1 0 l)⟩,i.1,c⟩

#print axioms recurrence
#print axioms unique_prefix
#print axioms bounded_fits
#print axioms forced_minimal
#print axioms chain_minimal
end AbelianSpectra.Scalar
