import GraphStages

/-!
# Complete classification on the graph semigroups

Allowing all infinite index sets costs at most one vertex per failed
order above two when the second order succeeds. Decreasing chains then
require an infinite clique as soon as a single higher order fails.
If the square fails, no graph restriction is left.
-/

set_option autoImplicit false
namespace ProductIntersections.GraphCode
open E
universe u v

variable {V : Type u} {Q : Type v} {G : Graph V} {L : Family V}
  {X : Nat → Prop} {D : Nat → Family (Key V)}

theorem sanity {S : Type u} {C : Family S} {A : Q → Family S} {f : Law S}
    (r : General.Realizes f C X A) : ¬ X 0 ∧ X 1 := by
  refine ⟨fun z => Nat.lt_irrefl 0 (((r.orders 0).mp z).1),?_⟩
  exact (r.orders 1).mpr ⟨by omega,fun x =>
    ⟨fun w q => Word.one.mpr ((r.core x).mp (Word.one.mp w) q),
      fun w => Word.one.mpr ((r.core x).mpr fun q => Word.one.mp (w q))⟩⟩

theorem Plan.indexed (p : Plan G L X D) (n : General.InfiniteType Q) (z : ¬ X 0) (o : X 1) :
    General.InFamily Q (law G) (Core L) X := by
  obtain ⟨f,onto⟩ := General.split_index n
  let g : Q → Nat := fun q => Sum.elim (fun _ => 0) id (f q)
  have out : Function.Surjective g := by
    intro k
    obtain ⟨q,e⟩ := onto (.inr k)
    exact ⟨q,by simp [g,e]⟩
  exact ⟨_,(varies L X D).pull g out,(p.realizes z o).pull g out⟩

theorem Plan.chain (p : Plan G L X D) (d : Decreasing D) (z : ¬ X 0) (o : X 1) :
    InFamily (law G) (Core L) X := by
  have dec : Decreasing (stage L X D) := by
    rintro i j ij x (c|⟨n,g,rfl⟩|⟨k,v,rfl⟩|⟨b,n,g,rfl⟩)
    · exact .inl c
    · exact .inr (.inl ⟨n,Nat.le_trans ij g,rfl⟩)
    · exact stage_at k (d i j ij _ v)
    · exact .inr (.inr (.inr ⟨b,n,Nat.le_trans ij g,rfl⟩))
  have drops : ∀ q, Drop (stage L X D) q := by
    intro q
    refine ⟨Neutral q,neutral_stage _,fun t => ?_⟩
    have := later q (q+1) t
    omega
  exact ⟨_,original_chain.mpr ⟨dec,fun q => ⟨q,Nat.le_refl _,drops q⟩⟩,
    fun x => (p.core x).symm,(p.realizes z o).orders⟩

def slots (X : Nat → Prop) (f : Nat → V) (q : Nat) : Family (Key V) :=
  fun i => ∃ n, ¬ X (n+3) ∧ i=⟨f (n+3),n,q⟩

theorem slot_plan {f : Nat → V} (h : X 2 →
    (∀ h, Late X h → L (f h) ∧ G.allowed h (f h)) ∧ ∀ h k, Late X h → Late X k → h ≠ k → G.adj (f h) (f k)) :
    Plan G L X (slots X f) := by
  constructor
  · rintro q _ ⟨n,_,rfl⟩
    exact Nat.le_refl _
  · intro p q
    constructor
    · rintro _ ⟨n,t,rfl⟩
      exact (h p).1 _ ⟨by omega,t⟩
    · rintro _ _ ⟨n,t,rfl⟩ ⟨m,u,rfl⟩ ne
      have diff : n ≠ m := fun e => ne (by rw [e])
      exact (h p).2 _ _ ⟨by omega,t⟩ ⟨by omega,u⟩ (by omega)
  · rintro q _ ⟨_,t,rfl⟩
    exact t
  · rintro q h ⟨l,t⟩
    rw [show h=(h-3)+3 by omega] at t ⊢
    exact ⟨_,⟨h-3,t,rfl⟩,rfl⟩

/-- Problem 2 for this commutative semigroup, including any infinite Q. -/
theorem indexed_iff (d : V) (n : General.InfiniteType Q) :
    General.InFamily Q (law G) (Core L) X ↔
      ¬ X 0 ∧ X 1 ∧ (X 2 → Fits G L X) := by
  constructor
  · rintro ⟨A,_,r⟩
    exact ⟨(sanity r).1,(sanity r).2,read_indexed d r⟩
  · rintro ⟨z,o,h⟩
    by_cases good : X 2
    · obtain ⟨f,u⟩ := h good
      exact (slot_plan (f:=f) (fun _ => u)).indexed n z o
    exact (slot_plan (f:=fun _ => d) (fun p => False.elim (good p))).indexed n z o

def stream (X : Nat → Prop) (f : Nat → V) (q : Nat) : Family (Key V) :=
  fun i => ∃ n, q ≤ n ∧ ¬ X (task n+3) ∧ i=⟨f n,task n,n⟩

theorem stream_dec (X : Nat → Prop) (f : Nat → V) : Decreasing (stream X f) := by
  rintro i j le a ⟨n,p,r,t⟩
  exact ⟨n,Nat.le_trans le p,r,t⟩

theorem stream_plan {f : Nat → V}
    (h : X 2 →
      (∀ n, ¬ X (task n+3) → L (f n) ∧ G.allowed (task n+3) (f n)) ∧
      ∀ n m, ¬ X (task n+3) → ¬ X (task m+3) → n ≠ m → G.adj (f n) (f m)) :
    Plan G L X (stream X f) := by
  constructor
  · rintro q _ ⟨n,p,_,rfl⟩
    exact p
  · intro p q
    constructor
    · rintro _ ⟨n,_,t,rfl⟩
      exact (h p).1 n t
    · rintro _ _ ⟨n,_,t,rfl⟩ ⟨m,_,u,rfl⟩ ne
      exact (h p).2 n m t u (fun e => ne (by rw [e]))
  · rintro q _ ⟨_,_,t,rfl⟩
    exact t
  · rintro q h ⟨l,t⟩
    obtain ⟨n,p,e⟩ := scheduled (h-3) q
    have a : task n+3=h := by omega
    exact ⟨_,⟨n,p,by rwa [a],rfl⟩,a⟩

/-- Problem 6 for the very same operation and core. -/
theorem decreasing_iff (d : V) (all : ∀ h v, G.allowed h v) :
    InFamily (law G) (Core L) X ↔
      ¬ X 0 ∧ X 1 ∧ (X 2 → (∃ h, Late X h) → InfiniteClique G L) := by
  constructor
  · rintro ⟨A,c,b,e⟩
    have r : General.Realizes (mul G) (Core L) X A := ⟨fun x => (b x).symm,e⟩
    exact ⟨(sanity r).1,(sanity r).2,fun p ⟨_,f⟩ =>
      read_decreasing r (original_chain.mp c).1 p f⟩
  · rintro ⟨z,o,h⟩
    by_cases t : X 2 ∧ ∃ j, Late X j
    · obtain ⟨f,k⟩ := h t.1 t.2
      exact (stream_plan (f:=f) (fun _ => ⟨fun j _ => ⟨k.1 j,all _ _⟩,
        fun i j _ _ => k.2 i j⟩)).chain (stream_dec _ _) z o
    exact (stream_plan (f:=fun _ => d) (fun a =>
      ⟨fun n u => False.elim (t ⟨a,task n+3,by omega,u⟩),
       fun n _ u _ _ => False.elim (t ⟨a,task n+3,by omega,u⟩)⟩)).chain
        (stream_dec _ _) z o

def JustTwo (h : Nat) : Prop := 1 ≤ h ∧ h ≤ 2

theorem fits_two (all : ∀ h v, G.allowed h v) : Fits G L JustTwo ↔ InfiniteClique G L := by
  have late (n : Nat) : Late JustTwo (n+3) := by unfold Late JustTwo; omega
  constructor
  · rintro ⟨f,p,q⟩
    exact ⟨fun n => f (n+3),fun n => (p _ (late n)).1,fun i j ne =>
      q _ _ (late i) (late j) (by omega)⟩
  · rintro ⟨f,p,q⟩
    exact ⟨f,fun n _ => ⟨p n,all _ _⟩,fun i j _ _ => q i j⟩

theorem hard_pair (d : V) (n : General.InfiniteType Q) (all : ∀ h v, G.allowed h v) :
    (General.InFamily Q (law G) (Core L) JustTwo ↔ InfiniteClique G L) ∧
    (InFamily (law G) (Core L) JustTwo ↔ InfiniteClique G L) := by
  rw [indexed_iff d n,decreasing_iff d all,fits_two all]
  have fail : ∃ h, Late JustTwo h := ⟨3,by unfold Late JustTwo; omega⟩
  simp [fail,show ¬ JustTwo 0 by unfold JustTwo; omega,
    show JustTwo 1 by unfold JustTwo; omega,show JustTwo 2 by unfold JustTwo; omega]

#print axioms indexed_iff
#print axioms decreasing_iff
#print axioms hard_pair
end ProductIntersections.GraphCode
