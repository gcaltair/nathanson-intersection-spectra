import IntegerProbes

/-! Turning a permitted mixed sum into an ordinary sum at its exact cost. -/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections

def Defect (s : Stage) (h : Nat) (x : Int) :=
  (∃ a, s.D a ∧ h=cost a ∧ x=a.val) ∨
  ∃ a b, s.D a ∧ s.D b ∧ ¬ Joint a b ∧ h=cost a+cost b ∧ x=a.val+b.val

def Allowed (s : Stage) (h : Nat) (x : Int) :=
  ∃ F, Expr s.C s.D F h x ∧ (mass F < h ∨ 3 ≤ F.length ∨ ∃ a b, F=[a,b] ∧ Joint a b)

variable {L F : List Marker} {h k d N : Nat} {x y M : Int} {s : Stage}

theorem Allowed.safe (p : Allowed s h x) (m : Mix s.C s.D k y) :
    ¬ Defect s (k+h) (y+x) := by
  obtain ⟨F,e,q⟩ := p
  obtain ⟨R,r⟩ := m
  have old := r.budget
  have both := r.add e
  rintro (⟨a,t,l,z⟩|⟨a,b,i,j,bad,l,z⟩) <;> rw [l,z] at both
  · have eq := s.rigid.single a t _ both
    have v := congrArg mass eq
    have w := congrArg List.length eq
    simp only [mass_append,mass_cons,mass_nil,Nat.add_zero,List.length_append,
      List.length_cons,List.length_nil] at v w
    rcases q with q|q|⟨u,t,rfl,_⟩
    · omega
    · omega
    simp only [List.length_cons,List.length_nil] at w
    omega
  · have eq := s.rigid.double a b i j bad _ both
    have len : (R++F).length = 2 := eq.elim (fun f => by rw [f]; rfl) (fun f => by rw [f]; rfl)
    have val : mass (R++F) = cost a+cost b :=
      eq.elim (fun f => by simp [f]) (fun f => by simp [f,Nat.add_comm])
    rw [List.length_append] at len
    rw [mass_append] at val
    rcases q with q|q|⟨u,v,rfl,w⟩
    · omega
    · omega
    simp only [List.length_cons,List.length_nil] at len
    have z := List.eq_nil_of_length_eq_zero (show R.length=0 by omega)
    subst R
    simp only [List.nil_append,List.cons.injEq,and_true] at eq
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bad w
    · exact bad (flip_joint w)

theorem Allowed.mix (p : Allowed s h x) : Mix s.C s.D h x := ⟨_,p.choose_spec.1⟩

def enlarge (C : Family) (d : Nat) (y M : Int) (z : Int) := C z ∨ Block d y M z

theorem split_block (e : Expr (enlarge s.C d y M) s.D L h x) :
    ∃ i t u v, h=i+u+v ∧ x=t+u*M+v*(y-d*M) ∧ Expr s.C s.D L i t := by
  obtain ⟨j,w,r,n,z⟩ := e.ordinary
  obtain ⟨i,k,b,c,l,g,f,p⟩ := r.partition (P:=s.C) (Q:=Block d y M) (fun _ => id)
  obtain ⟨u,v,a,m⟩ := block_counts p
  exact ⟨i+mass L,b+worth L,u,v,by omega,by omega,e.valid,⟨i,b,f,rfl,rfl⟩⟩

theorem rollback (p : Allowed s (d+1) y)
    (big : N+N*N+N*y.natAbs < M.natAbs) (cap : s.B ≤ N)
    (l : h ≤ N) (v : x.natAbs ≤ N)
    (e : Expr (enlarge s.C d y M) s.D L h x) :
    Mix s.C s.D h x ∧ (Defect s h x → Expr s.C s.D L h x) := by
  obtain ⟨i,t,u,j,a,b,r⟩ := split_block e
  have bt := Nat.le_trans (s.cap.bound r) (Nat.mul_le_mul (show i ≤ N by omega) cap)
  obtain ⟨z,w⟩ := balance big bt (by omega) v b
  have f : h=i+j*(d+1) := by rw [Nat.mul_succ]; omega
  have m : Mix s.C s.D i t := ⟨_,r⟩
  cases j with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at f
    simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at w
    rw [f,w]
    exact ⟨m,fun _ => r⟩
  | succ j =>
    rw [Nat.succ_mul,←Nat.add_assoc] at f
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,←Int.add_assoc] at w
    have low := m.add ((Mix.closed s.C s.D).scale p.mix j)
    rw [f,w]
    exact ⟨low.add p.mix,fun bad => False.elim (p.safe low bad)⟩

theorem fill (s : Stage) (d : Nat) (y : Int) (p : Allowed s (d+1) y) :
    ∃ u, Ext s u ∧ Fold u.C (d+1) y := by
  let N := s.K+2*s.B
  let M : Int := ↑(N+N*N+N*y.natAbs+1)
  have big : N+N*N+N*y.natAbs < M.natAbs := by unfold M; rw [Int.natAbs_natCast]; omega
  have u : s.B ≤ N := by unfold N; omega
  have old : s.K ≤ N := by unfold N; omega
  have b : 2*s.B ≤ N := by unfold N; omega
  have cap (z : Int) (e : Block d y M z) : z.natAbs ≤ M.natAbs+(y-d*M).natAbs := by
    rcases e with rfl | rfl <;> omega
  have r : Rigidity (enlarge s.C d y M) s.D := by
    constructor
    · intro a i L e
      obtain ⟨f,g⟩ := s.cap.marks a i
      exact s.rigid.single a i L ((rollback p big u (by omega) (by omega) e).2
        (.inl ⟨a,i,rfl,rfl⟩))
    · intro a b i j k L e
      obtain ⟨f,g⟩ := s.cap.marks a i
      obtain ⟨m,n⟩ := s.cap.marks b j
      have := Int.natAbs_add_le a.val b.val
      exact s.rigid.double a b i j k L ((rollback p big u (by omega) (by omega) e).2
        (.inr ⟨a,b,i,j,k,rfl,rfl⟩))
  refine ⟨⟨enlarge s.C d y M,s.D,_,s.K,s.cap.extend_core cap,r⟩,
    ⟨fun _ e => .inl e,fun _ => id,Nat.le_refl _,?_⟩,
    (Block.fold d y M).mono (fun _ t => .inr t)⟩
  rintro h x l v ⟨L,e⟩
  exact (rollback p big u (by omega) (by omega) e).1

#print axioms fill
end IntegerEncoding
