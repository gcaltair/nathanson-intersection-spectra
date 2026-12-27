import CoverLaw

/-!
Two exact cover conditions from the same multiplication table.
The order pattern throughout is every positive order except 3.
-/
set_option autoImplicit false
namespace ProductIntersections.Covers
open E
universe u v w
variable {I : Type u} {J : Type v} {Q : Type w} {D : J → I → Prop}
  {P : Family (Key J)} {x : E I J} {W : Q → Family (Key J)}

abbrev X := General.Threshold.ExceptThree
def Cover (Q : Type w) (D : J → I → Prop) := ∃ f : Q → J, ∀ i, ∃ q, D (f q) i
def Eventual (D : J → I → Prop) :=
  ∃ f : Nat → J, ∀ i, ∃ q, ∀ n, q ≤ n → D (f n) i

theorem stage_atom {j : Key J} : stage (I:=I) P (atom j) ↔ P j := by
  simp [stage,core]

theorem square_shape (p : Word (mul D) (stage P) 2 x) :
    x=zero ∨ (∃ j, P j ∧ x = square j) ∨ ∃ i j, P j ∧ ¬ D j.1 i ∧ x=pair i := by
  obtain ⟨_,l,⟨a,L,rfl,rfl⟩,g⟩ := p
  cases L with
  | nil => simp at l
  | cons b R =>
    have : R = [] := by simpa using l
    subst R
    have m := g a (by simp)
    have n := g b (by simp)
    rw [List.foldl_cons,List.foldl_nil]
    rcases m with p|⟨j,w,rfl⟩ <;> rcases n with q|⟨k,v,rfl⟩
    · exact .inl (core_mul D p q)
    · rcases p with rfl|⟨i,rfl⟩
      · exact .inl rfl
      by_cases t : D k.1 i
      · exact .inl (by simp [mul,t])
      exact .inr (.inr ⟨i,k,v,t,by simp [mul,t]⟩)
    · rcases q with rfl|⟨i,rfl⟩
      · exact .inl rfl
      by_cases t : D j.1 i
      · exact .inl (by simp [mul,t])
      exact .inr (.inr ⟨i,j,w,t,by simp [mul,t]⟩)
    · by_cases t : j=k
      · subst k; exact .inr (.inl ⟨j,w,by simp [mul]⟩)
      · exact .inl (by simp [mul,t])

structure Plan (D : J → I → Prop) (W : Q → Family (Key J)) : Prop where
  index : Nonempty Q
  has : ∀ q, ∃ j, W q j
  missing : ∀ j, ∃ q, ¬ W q j
  covers : ∀ i, ∃ q, ∀ j, W q j → D j.1 i

theorem Plan.square (p : Plan D W) (g : ∀ q, Word (mul D) (stage (W q)) 2 x) : x=zero := by
  obtain ⟨n⟩ := p.index
  rcases square_shape (g n) with e|⟨j,_,rfl⟩|⟨i,_,_,_,rfl⟩
  · exact e
  · obtain ⟨q,no⟩ := p.missing j
    rcases square_shape (g q) with f|⟨b,u,f⟩|⟨_,_,_,_,f⟩
    · contradiction
    · exact False.elim (no ((E.square.inj f).symm ▸ u))
    · contradiction
  · obtain ⟨q,h⟩ := p.covers i
    rcases square_shape (g q) with f|⟨_,_,f⟩|⟨y,j,u,d,f⟩
    · contradiction
    · contradiction
    obtain rfl := E.pair.inj f
    exact False.elim (d (h _ u))

theorem Plan.inter (p : Plan D W) (x : E I J) : core x ↔ ∀ q, stage (W q) x := by
  constructor
  · exact fun f _ => .inl f
  intro r
  obtain ⟨n⟩ := p.index
  rcases r n with c|⟨j,_,rfl⟩
  · exact c
  · obtain ⟨q,no⟩ := p.missing j
    exact False.elim (no (stage_atom.mp (r q)))

theorem Plan.realizes (p : Plan D W) :
    General.Realizes (mul D) core X (fun q => stage (W q)) := by
  refine ⟨p.inter,fun h => ?_⟩
  constructor
  · rintro ⟨u,d⟩
    refine ⟨u,fun z => ⟨fun w _ => w.mono fun _ t => .inl t,?_⟩⟩
    intro w
    by_cases t : h=1
    · subst h
      exact Word.one.mpr ((p.inter z).mpr fun q => Word.one.mp (w q))
    have e : z=zero := by
      by_cases k : h=2
      · subst h; exact p.square w
      obtain ⟨n⟩ := p.index
      exact long_trivial (by omega) (w n)
    rw [e]
    exact core_word u
  · rintro ⟨u,g⟩
    refine ⟨u,fun e => ?_⟩
    subst h
    have v := (g cube).mpr fun q => by
      obtain ⟨j,a⟩ := p.has q
      exact cube_word (j:=j) (stage_atom.mpr a)
    have := core_trivial (by omega) v
    contradiction

variable {A : Q → Family (E I J)}

theorem read (r : General.Realizes (mul D) core X A) :
    (∀ q, ∃ j, A q (atom j)) ∧ ∀ i, ∃ q, ¬ Word (mul D) (A q) 2 (pair i) := by
  obtain ⟨z,no,g⟩ := r.bad (h:=3) ⟨by omega,fun t => t.2 rfl⟩
  have nz : z ≠ zero := by rintro rfl; exact no (core_word (by omega))
  constructor
  · intro q
    obtain ⟨j,t,_⟩ := needs_atom (g q) nz
    exact ⟨j,t⟩
  · intro i
    apply r.avoid (show X 2 from ⟨by omega,by omega⟩)
    intro f
    have := core_trivial (by omega) f
    contradiction

theorem cover_iff (q : General.InfiniteType Q) :
    General.InFamily Q (law D) core X ↔ Cover Q D := by
  constructor
  · rintro ⟨A,_,r⟩
    obtain ⟨a,g⟩ := read (D:=D) r
    refine ⟨fun t => (a t).choose.1,fun i => ?_⟩
    obtain ⟨t,m⟩ := g i
    exact ⟨t,forced (fun z f => (r.core z).mp f t) m (a t).choose_spec⟩
  · rintro ⟨f,g⟩
    obtain ⟨t,_,_⟩ := q []
    obtain ⟨u,onto⟩ := General.split_index q
    let a : Q → Key J := fun r => Sum.elim (fun b => (f b,0)) (fun n => (f t,n)) (u r)
    let W : Q → Family (Key J) := fun r j => j=a r
    have p : Plan D W := by
      refine ⟨⟨t⟩,fun _ => ⟨_,rfl⟩,?_,?_⟩
      · intro j
        obtain ⟨r,e⟩ := onto (.inr (j.2+1))
        exact ⟨r,fun h => by
          have := congrArg Prod.snd (show j=a r from h)
          simp [a,e] at this⟩
      · intro i
        obtain ⟨v,h⟩ := g i
        obtain ⟨r,e⟩ := onto (.inl v)
        refine ⟨r,?_⟩
        rintro _ rfl
        simpa [a,e]
    have large : Unbounded (fun z : E I J => ¬ core z) := by
      have j : Function.Injective (fun n => (atom (f t,n) : E I J)) :=
        fun _ _ e => congrArg Prod.snd (E.atom.inj e)
      intro L
      obtain ⟨_,⟨n,rfl⟩,d⟩ := General.infinite_range j L
      exact ⟨_,by simp [core],d⟩
    exact p.realizes.extend q large

theorem eventual_iff : InFamily (law D) core X ↔ Eventual D := by
  constructor
  · rintro ⟨A,c,b,w⟩
    have r : General.Realizes (mul D) core X A := ⟨fun x => (b x).symm,w⟩
    obtain ⟨a,g⟩ := read r
    refine ⟨fun t => (a t).choose.1,fun i => ?_⟩
    obtain ⟨t,m⟩ := g i
    refine ⟨t,fun n l => ?_⟩
    have d := (original_chain.mp c).1 t n l
    exact forced (fun z f => (r.core z).mp f t) m (d _ (a n).choose_spec)
  · rintro ⟨f,g⟩
    let W : Nat → Family (Key J) := fun r j => ∃ n, r ≤ n ∧ j=(f n,n)
    have p : Plan D W := by
      refine ⟨⟨0⟩,fun r => ⟨_,r,Nat.le_refl _,rfl⟩,?_,?_⟩
      · intro j
        refine ⟨j.2+1,?_⟩
        rintro ⟨n,b,e⟩
        rw [e] at b
        simp at b; omega
      · intro i
        obtain ⟨r,u⟩ := g i
        refine ⟨r,?_⟩
        rintro _ ⟨n,b,rfl⟩
        exact u n b
    have dec : Decreasing (fun q => stage (I:=I) (W q)) := by
      rintro i j l z (c|⟨a,⟨n,e,rfl⟩,rfl⟩)
      · exact .inl c
      exact .inr ⟨_,⟨n,Nat.le_trans l e,rfl⟩,rfl⟩
    have drop (q : Nat) : Drop (fun n => stage (I:=I) (W n)) q := by
      refine ⟨atom (f q,q),stage_atom.mpr ⟨q,Nat.le_refl _,rfl⟩,fun e => ?_⟩
      obtain ⟨n,l,k⟩ := stage_atom.mp e
      have t : q=n := congrArg Prod.snd k
      omega
    exact ⟨_,original_chain.mpr ⟨dec,fun q => ⟨q,Nat.le_refl _,drop q⟩⟩,
      fun z => (p.inter z).symm,p.realizes.orders⟩

#print axioms cover_iff
#print axioms eventual_iff
end ProductIntersections.Covers
