import GraphProducts

/-! # Extracting cliques from successful squares -/
set_option autoImplicit false
namespace ProductIntersections.GraphCode
open E
universe u v
variable {V : Type u} {Q : Type v} {G : Graph V} {L : Family V}
  {P : Family (E V)} {A : Q → Family (E V)} {X : Nat → Prop} {h : Nat}

def Safe (G : Graph V) (P : Family (E V)) := ¬ Word (mul G) P 2 sink

structure Admissible (G : Graph V) (L : Family V) (D : Family (Key V)) : Prop where
  legal : ∀ i, D i → L i.vertex ∧ G.allowed (cap i) i.vertex
  edges : ∀ i j, D i → D j → i ≠ j → G.adj i.vertex j.vertex

theorem Safe.plain (s : Safe G P) (b : P base) : Plain P := by
  intro i a p
  have bad := ((Word.one (op:=mul G)).mpr b).snoc p
  by_cases e : a=0
  · exact e
  simp [base,mul,e] at bad
  exact False.elim (s bad)

theorem Safe.read (s : Safe G P) (c : ∀ z, Core L z → P z) :
    Admissible G L (fun i => P (atom i)) := by
  constructor
  · intro i p
    constructor
    · apply Classical.byContradiction
      intro neg
      have a : P (seed (some i.vertex) 0) := c _ neg
      have w := ((Word.one (op:=mul G)).mpr a).snoc p
      simp [atom,mul] at w
      exact s w
    · apply Classical.byContradiction
      intro neg
      have w := ((Word.one (op:=mul G)).mpr (c base True.intro)).snoc p
      simp [base,atom,mul,neg] at w
      exact s w
  · intro i j p q ij
    apply Classical.byContradiction
    intro neg
    have w := ((Word.one (op:=mul G)).mpr p).snoc q
    simp [atom,mul,ij,neg] at w
    exact s w

def Late (X : Nat → Prop) (h : Nat) : Prop := 3 ≤ h ∧ ¬ X h

theorem no_shared_atom (r : General.Realizes (mul G) (Core L) X A) (i : Key V) :
    ¬ (∀ q, A q (atom i)) := fun e => (r.core (atom i)).mpr e

theorem read_failure (r : General.Realizes (mul G) (Core L) X A)
    (p : X 2) (f : Late X h) : ∀ q, ∃ i : Key V, cap i=h ∧ A q (atom i) := by
  obtain ⟨q₀,s⟩ := r.avoid p core_no_sink
  obtain ⟨x,b,m⟩ := r.bad (h:=h) ⟨by have := f.1; omega,f.2⟩
  have hs : x ≠ sink := fun e => b (e.symm ▸ core_long f.1)
  have ht : x ≠ two := fun e => no_two f.1 (e ▸ m q₀)
  have hp := (show Safe G (A q₀) from s).plain ((r.core base).mp True.intro q₀)
  have h2 := f.1
  obtain ⟨i,_,d|⟨d,_⟩⟩ := plain_word hp (by omega) (m q₀) hs ht
  · subst x
    apply False.elim
    apply no_shared_atom r i
    intro q
    have w := m q
    rw [← Nat.sub_add_cancel (show 1 ≤ h by omega)] at w
    simp only [Nat.add_sub_cancel] at w
    exact (read_rod w).2 rfl
  · subst x
    intro q
    obtain ⟨j,e,_,a⟩ := read_top (by omega) (m q)
    exact ⟨j,e,a rfl⟩

def Fits (G : Graph V) (L : Family V) (X : Nat → Prop) : Prop :=
  ∃ f : Nat → V, (∀ h, Late X h → L (f h) ∧ G.allowed h (f h)) ∧
    ∀ h k, Late X h → Late X k → h ≠ k → G.adj (f h) (f k)

def InfiniteClique (G : Graph V) (L : Family V) : Prop :=
  ∃ f : Nat → V, (∀ h, L (f h)) ∧ ∀ h k, h ≠ k → G.adj (f h) (f k)

theorem read_indexed (d : V) (r : General.Realizes (mul G) (Core L) X A)
    (p : X 2) : Fits G L X := by
  obtain ⟨q,s⟩ := r.avoid p core_no_sink
  have ok := (show Safe G (A q) from s).read (L:=L) (fun z c => (r.core z).mp c q)
  have pick (h : Nat) : ∃ i : Key V, Late X h → cap i=h ∧ A q (atom i) := by
    by_cases e : Late X h
    · obtain ⟨i,b⟩ := read_failure r p e q
      exact ⟨i,fun _ => b⟩
    exact ⟨⟨d,0,0⟩,fun f => False.elim (e f)⟩
  refine ⟨fun h => (pick h).choose.vertex,fun h e => ?_,?_⟩
  · have a := (pick _).choose_spec e
    have b := ok.legal _ a.2
    rw [a.1] at b
    exact b
  intro h k u w ne
  obtain ⟨a,b⟩ := (pick h).choose_spec u
  obtain ⟨c,t⟩ := (pick k).choose_spec w
  exact ok.edges _ _ b t (fun g => ne (a.symm.trans ((congrArg cap g).trans c)))

theorem read_decreasing {B : Nat → Family (E V)}
    (r : General.Realizes (mul G) (Core L) X B)
    (bc : Decreasing B) (p : X 2) (f : Late X h) :
    InfiniteClique G L := by
  obtain ⟨q,s⟩ := r.avoid p core_no_sink
  have ok := (show Safe G (B q) from s).read (L:=L) (fun z c => (r.core z).mp c q)
  have inf : Unbounded (fun i => B q (atom i)) := by
    intro F
    obtain ⟨n,cut⟩ := bc.avoid r.core (F.map atom)
    obtain ⟨i,_,a⟩ := read_failure r p f (n+q)
    exact ⟨i,bc _ _ (by omega) _ a,fun mem =>
      cut (atom i) (List.mem_map.mpr ⟨i,mem,rfl⟩) (bc _ _ (by omega) _ a)⟩
  obtain ⟨e,inj,mem⟩ := General.inject_nat inf
  exact ⟨fun t => (e t).vertex,fun t => (ok.legal _ (mem t)).1,
    fun j k ne => ok.edges _ _ (mem j) (mem k) (fun eq => ne (inj eq))⟩

#print axioms read_indexed
#print axioms read_decreasing
end ProductIntersections.GraphCode
