import IntegerGaps
import FixedHard

/-! A single integer core independent of the spectrum to be tested. -/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections
open ProductIntersections.Encoding (Tag tagNum tag_inj num num_injective)

inductive Request
| introduce (t : Tag)
| probe (h : Nat) (x : Int)
| represent (d : Nat) (y : Int)
| reserve (N d : Nat) (y : Int)

def intNum : Int → Nat
| .ofNat n => 2*n
| .negSucc n => 2*n+1

theorem int_inj : Function.Injective intNum := by
  intro a b
  cases a <;> cases b <;> simp [intNum] <;> omega

def serial : Request → List Nat
| .introduce t => [0,tagNum t]
| .probe h x => [1,h,intNum x]
| .represent d y => [2,d,intNum y]
| .reserve N d y => [3,N,d,intNum y]

theorem serial_inj : Function.Injective serial := by
  intro i j
  cases i <;> cases j <;> simp [serial]
  · exact fun e => tag_inj e
  · exact fun e f => ⟨e,int_inj f⟩
  · exact fun e f => ⟨e,int_inj f⟩
  · exact fun e f g => ⟨e,f,int_inj g⟩

noncomputable def ask (n : Nat) : Request := by
  classical
  exact if p : ∃ r, num (serial r) = ProductIntersections.task n then p.choose else .probe 0 0

theorem fair (r : Request) (k : Nat) : ∃ n, k≤n ∧ ask n = r := by
  obtain ⟨n,g,t⟩ := ProductIntersections.scheduled (num (serial r)) k
  have p : ∃ q, num (serial q) = ProductIntersections.task n := ⟨r,t.symm⟩
  refine ⟨n,g,?_⟩
  unfold ask
  rw [dite_eq_left p]
  exact serial_inj (num_injective (p.choose_spec.trans t))

def Served (s u : Stage) : Request → Prop
| .introduce t => ∃ a, u.D a ∧ a.tag=t
| .probe h x => ∃ M, u.C M ∧ h+1 ≤ u.K ∧ (x+M).natAbs ≤ u.K ∧
      (Mix u.C u.D (h+1) (x+M) → Mix u.C u.D h x)
| .represent d y => Allowed s (d+1) y → Fold u.C (d+1) y
| .reserve N d y => Gap u N d y

theorem step (s : Stage) (r : Request) : ∃ u, Ext s u ∧ Served s u r := by
  cases r with
  | introduce t => exact add_mark s t
  | probe h x => exact add_probe s h x
  | represent d y =>
    by_cases p : Allowed s (d+1) y
    · obtain ⟨u,e,f⟩ := fill s d y p
      exact ⟨u,e,fun _ => f⟩
    · exact ⟨s,Ext.refl s,fun v => False.elim (p v)⟩
  | reserve N d y => exact reserve s N d y

noncomputable def stage : Nat → Stage
| 0 => start
| n+1 => (step (stage n) (ask n)).choose

theorem next (n : Nat) : Ext (stage n) (stage (n+1)) :=
  (step (stage n) (ask n)).choose_spec.1

theorem serves (r : Request) (k : Nat) : ∃ n, k≤n ∧ Served (stage n) (stage (n+1)) r := by
  obtain ⟨n,g,t⟩ := fair r k
  exact ⟨n,g,t ▸ (show Served (stage n) (stage (n+1)) (ask n) from
    (step (stage n) (ask n)).choose_spec.2)⟩

theorem later {i j : Nat} (u : i≤j) : Ext (stage i) (stage j) := by
  induction j with
  | zero => have : i=0 := by omega
            subst i; exact Ext.refl _
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; exact Ext.refl _
    exact (ih (by omega)).trans (next j)

def core : Family := fun x => ∃ n, (stage n).C x
def marks : Marked := fun a => ∃ n, (stage n).D a

theorem inclC (n : Nat) (x : Int) : (stage n).C x → core x := fun e => ⟨n,e⟩
theorem inclD (n : Nat) (a : Marker) : (stage n).D a → marks a := fun e => ⟨n,e⟩
theorem zero_core : core 0 := ⟨0,rfl⟩

theorem finite_witness {α : Type} (P : Nat → α → Prop)
    (mono : ∀ {i j}, i ≤ j → ∀ a, P i a → P j a)
    (L : List α) (u : ∀ a ∈ L, ∃ n, P n a) : ∃ n, ∀ a ∈ L, P n a := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨⟨m,t⟩,p⟩ := List.forall_mem_cons.mp u
    obtain ⟨n,q⟩ := ih p
    exact ⟨m+n,List.forall_mem_cons.mpr ⟨mono (by omega) _ t,
      fun b g => mono (by omega) _ (q b g)⟩⟩

variable {L : List Marker} {h : Nat} {x : Int}

theorem locate (p : Expr core marks L h x) :
    ∃ n, Expr (stage n).C (stage n).D L h x := by
  obtain ⟨m,q⟩ := finite_witness (fun n => (stage n).D) (fun e => (later e).mark) L p.valid
  obtain ⟨i,t,⟨A,u,f,z⟩,v,r⟩ := p.ordinary
  obtain ⟨n,g⟩ := finite_witness (fun n => (stage n).C) (fun e => (later e).letter) A f
  exact ⟨m+n,fun a s => (later (by omega : m ≤ m+n)).mark a (q a s),
    ⟨i,t,⟨A,u,fun b w => (later (by omega : n ≤ m+n)).letter b (g b w),z⟩,v,r⟩⟩

theorem global_protection (n : Nat) : Protect (stage n) (Mix core marks) := by
  rintro h x t v ⟨L,e⟩
  obtain ⟨m,p⟩ := locate e
  have q := later (show n ≤ n+m by omega)
  have f := later (show m ≤ n+m by omega)
  exact q.back t v ⟨_,p.mono f.letter f.mark⟩

theorem global_rigidity : Rigidity core marks := by
  constructor
  · rintro a ⟨i,p⟩ L e
    obtain ⟨m,r⟩ := locate e
    have q := later (show i ≤ i+m by omega)
    have f := later (show m ≤ i+m by omega)
    exact (stage (i+m)).rigid.single a (q.mark _ p) _ (r.mono f.letter f.mark)
  · rintro a b ⟨i,p⟩ ⟨j,q⟩ k L e
    obtain ⟨m,r⟩ := locate e
    have g := later (show i ≤ i+j+m by omega)
    have l := later (show j ≤ i+j+m by omega)
    have f := later (show m ≤ i+j+m by omega)
    exact (stage (i+j+m)).rigid.double a b (g.mark _ p) (l.mark _ q) k _
      (r.mono f.letter f.mark)

#print axioms global_protection
#print axioms global_rigidity
end IntegerEncoding
