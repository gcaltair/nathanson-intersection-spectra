import GraphReads

/-! # Turning a choice of graph vertices into a literal indexed family -/

set_option autoImplicit false
namespace ProductIntersections.GraphCode
open E
universe u v
variable {V : Type u}

structure Plan (G : Graph V) (L : Family V) (X : Nat → Prop)
    (D : Nat → Family (Key V)) : Prop where
  fresh : ∀ q i, D q i → q ≤ i.copy
  legal : X 2 → ∀ q, Admissible G L (D q)
  correct : ∀ q i, D q i → ¬ X (cap i)
  provides : ∀ q h, Late X h → ∃ i, D q i ∧ cap i = h

def stage (L : Family V) (X : Nat → Prop) (D : Nat → Family (Key V))
    (q : Nat) : Family (E V) :=
  fun x => Core L x ∨ (∃ n, q ≤ n ∧ x=Neutral n) ∨
    (∃ i, D q i ∧ x=atom i) ∨ (¬ X 2 ∧ ∃ n, q ≤ n ∧ x=top n)

variable {G : Graph V} {L : Family V} {X : Nat → Prop}
  {D : Nat → Family (Key V)} {q h : Nat} {i : Key V} {x : E V}

theorem one_literal (p : stage L X D q (atom i)) : D q i := by
  rcases p with c|⟨n,_,e⟩|⟨j,u,e⟩|⟨_,n,_,e⟩
  · exact False.elim c
  · contradiction
  · have g := (E.rod.inj e).1
    exact g.symm ▸ u
  · contradiction

theorem plain_stage (q : Nat) : Plain (stage L X D q) := by
  rintro i a (p|⟨n,_,e⟩|⟨j,_,e⟩|⟨_,n,_,e⟩)
  · exact False.elim p
  · contradiction
  · exact (E.rod.inj e).2
  · contradiction

theorem stage_at (i : Key V) (a : D q i) : stage L X D q (atom i) :=
  .inr (.inr (.inl ⟨i,a,rfl⟩))

theorem neutral_stage (q : Nat) : stage L X D q (Neutral q) :=
  .inr (.inl ⟨q,Nat.le_refl _,rfl⟩)

theorem later (n q : Nat) (p : stage L X D q (Neutral n)) : q ≤ n := by
  rcases p with c|⟨m,t,e⟩|⟨_,_,e⟩|⟨_,_,_,e⟩
  · exact False.elim c
  · have := (E.seed.inj e).2
    omega
  · contradiction
  · contradiction

theorem varies (L : Family V) (X : Nat → Prop) (D : Nat → Family (Key V)) :
    General.Varies (stage L X D) := by
  have inj : Function.Injective (stage L X D) := by
    intro i j e
    exact Nat.le_antisymm (later j i (by rw [e]; exact neutral_stage j))
      (later i j (by rw [←e]; exact neutral_stage i))
  exact General.infinite_range inj

theorem Plan.core (p : Plan G L X D) : HasCore (stage L X D) (Core L) := by
  intro z
  refine ⟨fun c _ => .inl c,fun all => ?_⟩
  rcases all 0 with c|⟨n,_,rfl⟩|⟨j,_,rfl⟩|⟨_,n,_,rfl⟩
  · exact c
  · have := later n (n+1) (all _)
    omega
  · have := p.fresh (j.copy+1) j (one_literal (all _))
    omega
  · rcases all (n+1) with c|⟨_,_,e⟩|⟨_,_,e⟩|⟨_,a,r,e⟩
    · exact c
    · contradiction
    · contradiction
    · have := E.top.inj e
      omega

theorem Plan.clean (p : Plan G L X D) (good : X 2) (q : Nat) :
    Safe G (stage L X D q) := by
  intro bad
  obtain ⟨x,y,hx,hy,e⟩ := two_letters bad
  have shape (z : E V) (hz : stage L X D q z) :
      (∃ v a, z=seed v a ∧ ∀ i, D q i → v ≠ some i.vertex) ∨
      ∃ i, D q i ∧ z=atom i := by
    rcases hz with c|⟨a,_,rfl⟩|s|⟨ng,_⟩
    · obtain ⟨v,rfl⟩ := core_seed c
      exact .inl ⟨v,0,rfl,fun i hi e => by subst v; exact c ((p.legal good q).legal _ hi).1⟩
    · exact .inl ⟨none,a+1,rfl,by simp⟩
    · exact .inr s
    · exact False.elim (ng good)
  rcases shape x hx with ⟨a,b,rfl,u⟩|⟨i,d,rfl⟩ <;>
    rcases shape y hy with ⟨c,t,rfl,f⟩|⟨j,g,rfl⟩
  · contradiction
  · simp [atom,mul,u j g,((p.legal good q).legal j g).2] at e
  · simp [atom,mul,f i d,((p.legal good q).legal i d).2] at e
  · by_cases k : i=j
    · subst j
      have l : 2 < cap i := by unfold cap; omega
      simp [atom,mul,castRod,l] at e
    have ad := (p.legal good q).edges i j d g k
    simp [atom,mul,k,ad] at e

theorem Plan.rod_out (p : Plan G L X D) (i : Key V) (h : Nat) :
    ¬ ∀ q, Word (mul G) (stage L X D q) (h+1) (rod i h) := by
  intro w
  have c := (p.core (atom i)).mpr (fun q => (read_rod (w q)).2 rfl)
  exact c

theorem Plan.good_word (p : Plan G L X D) (l : 2 ≤ h) (good : X h)
    (w : ∀ q, Word (mul G) (stage L X D q) h x) :
    Word (mul G) (Core L) h x := by
  by_cases t : x=two
  · subst x
    by_cases h2 : h=2
    · subst h
      exact core_two
    exact False.elim (no_two (by omega) (w 0))
  by_cases s : x=sink
  · subst x
    by_cases h2 : h=2
    · subst h
      exact False.elim (p.clean good 0 (w 0))
    exact core_long (by omega)
  obtain ⟨i,m,rfl|⟨_,e⟩⟩ := plain_word (plain_stage _) l (w 0) s t
  · apply False.elim
    apply p.rod_out i (h-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)]
  · exact False.elim (p.correct _ _ (one_literal m) (e.symm ▸ good))

theorem Plan.fail_word (p : Plan G L X D) (l : 2 ≤ h) (bad : ¬ X h) :
    ∃ y, ¬ Word (mul G) (Core L) h y ∧ ∀ q, Word (mul G) (stage L X D q) h y := by
  by_cases e : h = 2
  · subst h
    refine ⟨sink,core_no_sink,fun q => ?_⟩
    have a : stage L X D q base := .inl True.intro
    have b : stage L X D q (top q) := .inr (.inr (.inr ⟨bad,q,Nat.le_refl _,rfl⟩))
    exact ((Word.one (op:=mul G)).mpr a).snoc b
  have hg : 3 ≤ h := by omega
  refine ⟨top h,fun w => ?_,fun q => ?_⟩
  · have := core_long_only hg w
    contradiction
  · obtain ⟨i,f,rfl⟩ := p.provides q h ⟨hg,bad⟩
    exact atom_top (stage_at _ f)

theorem Plan.realizes (p : Plan G L X D) (z : ¬ X 0) (o : X 1) :
    General.Realizes (mul G) (Core L) X (stage L X D) := by
  refine ⟨p.core,fun h => ⟨fun hx => ⟨?_,?_⟩,?_⟩⟩
  · by_cases e : h=0
    · exact False.elim (z (e ▸ hx))
    omega
  · intro x
    refine ⟨fun w => p.core.lift w,fun w => ?_⟩
    match h with
    | 0 => exact False.elim (z hx)
    | 1 => exact Word.one.mpr ((p.core _).mpr (fun q => Word.one.mp (w q)))
    | h+2 => exact p.good_word (by omega) hx w
  · rintro ⟨l,g⟩
    apply Classical.byContradiction
    intro e
    have h2 : 2 ≤ h := by
      by_cases h1 : h=1
      · exact False.elim (e (h1 ▸ o))
      omega
    obtain ⟨y,a,b⟩ := p.fail_word h2 e
    exact a ((g y).mpr b)

#print axioms Plan.realizes
#print axioms varies
end ProductIntersections.GraphCode
