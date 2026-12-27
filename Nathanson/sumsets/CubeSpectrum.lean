import CubeObstruction

/-!
# Complete spectra for the eight-point cube

The law has one restriction involving three distinct orders. Removing
that restriction would permit the missing intersection. The result holds
both for every prescribed infinite index set and for decreasing sequences.
-/
set_option autoImplicit false
namespace AbelianSpectra.Cube
open Scalar Nathanson
universe v
variable {d h k l : Nat} {x y : Int} {X Y : Set Nat} {w : Nat → Int}

structure Law (d : Nat) (X : Set Nat) : Prop where
  zero : 0∉X
  one : 1∈X
  tail : InitialTail (fun h => h∈X) (T d+1)
  jumps : ∀ h l : Nat, 1 < h → h < l → l ≤ T d → h∉X → l∈X → h=d ∨ h=d+1
  cross : T d∈X → d∈X ∨ d+1∈X

theorem exceptional (a : w∈Picks (core d) Y (T d+1))
    (c : Scalar.Clean (core d) Y (Scalar.Rows 0 (Seed (core d) Y w) ∅))
    (p : 1 < h) (b : h < l) (t : l ≤ T d) (f : h∉Y) (z : l∈Y) :
    h=d ∧ Layer d d (U d) (w h) ∨ h=d+1 ∧ Layer d (d+1) (V d) (w h) := by
  have e : Below Y h := ⟨l,z,b.le⟩
  have r : Gen (Seed (core d) Y w) 0 ∅ h (w h) :=
    .given ⟨e,.inr ⟨p,f,rfl⟩⟩
  have s : core d ⊆ Seed (core d) Y w 1 :=
    fun _ u => ⟨⟨1,a.2.1,le_rfl⟩,.inl ⟨rfl,u⟩⟩
  have g : Hidden d h l (w h) := by
    intro y q
    have u := Gen.add r (Gen.sums s q)
    rw [show h+(l-h)=l by omega] at u
    exact c l z u
  exact ((hidden_iff b t).mp g).resolve_left (a.2.2.2.2 h e p f)

theorem necessary (hd : 2 ≤ d) (a : X∈Strip.Rule (core d) (T d+1)) : Law d X := by
  obtain ⟨t,w,p,c⟩ := a
  have z : 0∉X := fun u => p.1 ⟨u,show 0 ≤ T d+1 by omega⟩
  refine ⟨z,p.2.1.1,t,?_,?_⟩
  · intro h l r b u f g
    have y := exceptional p c r b u (fun v => f v.1) ⟨g,show l ≤ T d+1 by omega⟩
    exact y.imp And.left And.left
  intro u
  by_contra q
  obtain ⟨r,s⟩ := not_or.mp q
  have r' : d∉X∩upto (T d+1) := fun v => r v.1
  have s' : d+1∉X∩upto (T d+1) := fun v => s v.1
  have u' : T d∈X∩upto (T d+1) := ⟨u,show T d ≤ T d+1 by omega⟩
  have i : d < T d := by unfold T; omega
  have j : d+1 < T d := by unfold T; omega
  have m := exceptional p c (by omega) i le_rfl r' u'
  have n := exceptional p c (by omega) j le_rfl s' u'
  have m' := (m.resolve_right fun v => by have := v.1; omega).2
  have n' := (n.resolve_left fun v => by have := v.1; omega).2
  apply clash m' n'
  have b : Gen (Seed (core d) (X∩upto (T d+1)) w) 0 ∅ d (w d) :=
    .given ⟨⟨_,u',i.le⟩,.inr ⟨by omega,r',rfl⟩⟩
  have b' : Gen (Seed (core d) (X∩upto (T d+1)) w) 0 ∅ (d+1) (w (d+1)) :=
    .given ⟨⟨_,u',j.le⟩,.inr ⟨by omega,s',rfl⟩⟩
  have v := Gen.add b b'
  rw [show d+(d+1)=T d by unfold T; omega] at v
  exact c _ u' v

theorem u_good (hd : 2 ≤ d) : Single.Good (core d) d (U d) :=
  goodU ⟨0,by omega,by omega,by ring⟩

theorem v_good (d : Nat) : Single.Good (core d) (d+1) (V d) :=
  goodV ⟨0,by omega,by omega,by ring⟩

theorem default_gap (t : h ≤ T d) : (h:Int)+1∉Sums (core d) h := by
  intro g
  obtain ⟨i,j,k,ai,_,aj,bj,ak,_,e⟩ := box.mp g
  have m : 0 ≤ M d := by have := m_pos d; omega
  have n : 0 ≤ N d := by have := n_pos d; omega
  have a : (h:Int)+1 < M d := by unfold M; unfold T at t; omega
  have b := layers d
  have v := mul_nonneg ai m
  by_cases p : 1 ≤ k
  · have r := mul_le_mul_of_nonneg_right p n
    rw [one_mul] at r
    omega
  rw [show k=0 by omega,zero_mul] at e
  by_cases u : 1 ≤ i
  · have s := mul_le_mul_of_nonneg_right u m
    rw [one_mul] at s
    omega
  rw [show i=0 by omega,zero_mul] at e
  omega

def proposed (d h : Nat) : Int :=
  if 1 < h ∧ h ≤ T d then
    if h=d then U d else if h=d+1 then V d else (h:Int)+1
  else 0

theorem proposed_bounds (hd : 2 ≤ d) (h : Nat) :
    0 ≤ proposed d h ∧ proposed d h ≤ (h:Int)*D d := by
  have f := diameter d
  have m := mul_le_mul_of_nonneg_left (show (2:Int) ≤ D d by omega)
    (show 0 ≤ (h:Int) by omega)
  unfold proposed
  split
  · next t =>
    split
    · next e =>
      subst h
      exact (extend (u_good hd).toHole (Nat.lt_succ_self _)).bounds (by omega)
    split
    · next e =>
      subst h
      exact (extend (v_good d).toHole (Nat.lt_succ_self _)).bounds (by omega)
    omega
  omega

theorem picks (hd : 2 ≤ d) (a : Law d X) :
    proposed d∈Picks (core d) (X∩upto (T d+1)) (T d+1) := by
  refine ⟨fun p => a.zero p.1,⟨a.one,show 1 ≤ T d+1 by omega⟩,?_,?_,?_⟩
  · intro h
    by_cases b : h ≤ T d+1
    · have v := proposed_bounds hd h
      have p := mul_le_mul_of_nonneg_right (show (h:Int) ≤ ((T d+1:Nat):Int) by omega)
        (show 0 ≤ D d by have := diameter d; omega)
      exact full le_rfl v.1 (v.2.trans p)
    rw [proposed,ite_eq_right (by omega)]
    exact zero_mem d _
  · intro h u
    rw [proposed,ite_eq_right (by omega)]
  intro h b p q
  obtain ⟨l,z,f⟩ := b
  have t : l ≤ T d+1 := z.2
  have v : h ≠ l := by rintro rfl; exact q z
  have e : h ≤ T d := by omega
  rw [proposed,ite_eq_left ⟨p,e⟩]
  split
  · next g => subst h; exact (u_good hd).gap
  split
  · next g => subst h; exact (v_good d).gap
  exact default_gap e


/-- The rows needed below a success at or before T. -/
def Aug (d : Nat) (X : Set Nat) (h : Nat) (x : Int) :=
  x∈Sums (core d) h ∨ h=d ∧ d∉X ∧ x=U d ∨ h=d+1 ∧ d+1∉X ∧ x=V d

theorem Aug.add_sum (hd : 2 ≤ d) (p : Aug d X h x) (q : y∈Sums (core d) k) :
    Aug d X (h+k) (x+y) := by
  rcases p with p|⟨rfl,f,rfl⟩|⟨rfl,f,rfl⟩
  · exact .inl (sum_add p q)
  · rcases (u_good hd).toHole.extend q with g|⟨i,j⟩
    · exact .inl g
    exact .inr (.inl ⟨i,f,j⟩)
  rcases (v_good d).toHole.extend q with g|⟨i,j⟩
  · exact .inl g
  exact .inr (.inr ⟨i,f,j⟩)

theorem Aug.add (hd : 2 ≤ d) (a : Law d X) (z : l∈X) (t : l ≤ T d)
    (b : h+k ≤ l) (p : Aug d X h x) (q : Aug d X k y) : Aug d X (h+k) (x+y) := by
  have r (u : T d ≤ l) (f : d∉X) (g : d+1∉X) : False :=
    (a.cross (show T d∈X from (le_antisymm t u) ▸ z)).elim f g
  by_cases i : x∈Sums (core d) h
  · rw [add_comm x,Nat.add_comm]
    exact q.add_sum hd i
  by_cases j : y∈Sums (core d) k
  · exact p.add_sum hd j
  rcases Or.resolve_left p i with ⟨u,f,rfl⟩|⟨u,f,rfl⟩ <;>
    rcases Or.resolve_left q j with ⟨v,g,rfl⟩|⟨v,g,rfl⟩
  · rw [u,v]
    exact .inl (u_good hd).twice
  · exact (r (by unfold T; omega) f g).elim
  · exact (r (by unfold T; omega) g f).elim
  rw [u,v]
  exact .inl (v_good d).twice

def letters (d : Nat) (X : Set Nat) :=
  Seed (core d) (X∩upto (T d+1)) (proposed d)

theorem generated (hd : 2 ≤ d) (a : Law d X) (z : l∈X) (t : l ≤ T d)
    (p : Gen (letters d X) 0 ∅ h x) (b : h ≤ l) : Aug d X h x := by
  induction p with
  | zero => exact .inl (sums_zero _)
  | @given i y r =>
    rcases r.2 with ⟨rfl,v⟩|⟨u,f,rfl⟩
    · exact .inl (sum_one.mpr v)
    have g : i∉X := fun s => f ⟨s,show i ≤ T d+1 by omega⟩
    have m : i ≠ l := by rintro rfl; exact g z
    rw [proposed,ite_eq_left ⟨u,by omega⟩]
    rcases a.jumps i l u (by omega) t g z with q|q
    · subst i
      rw [ite_eq_left rfl]
      exact .inr (.inl ⟨rfl,g,rfl⟩)
    subst i
    rw [ite_eq_right (by omega),ite_eq_left rfl]
    exact .inr (.inr ⟨rfl,g,rfl⟩)
  | scalar r => exact (Set.notMem_empty _ r).elim
  | add _ _ f g => exact Aug.add hd a z t b (f (by omega)) (g (by omega))

theorem generated_bounds (hd : 2 ≤ d) (p : Gen (letters d X) 0 ∅ h x) :
    0 ≤ x ∧ x ≤ (h:Int)*D d := by
  induction p with
  | zero => simp
  | given r =>
    rcases r.2 with ⟨rfl,v⟩|⟨_,_,rfl⟩
    · exact bounds (sum_one.mpr v)
    exact proposed_bounds hd _
  | scalar r => exact (Set.notMem_empty _ r).elim
  | add _ _ f g =>
    rw [Int.natCast_add,add_mul]
    omega

theorem sufficient (hd : 2 ≤ d) (a : Law d X) : X∈Strip.Rule (core d) (T d+1) := by
  refine ⟨a.tail,proposed d,picks hd a,?_⟩
  intro h z x p
  by_cases t : h ≤ T d
  · rcases generated hd a z.1 t p le_rfl with g|⟨rfl,f,_⟩|⟨rfl,f,_⟩
    · exact g
    · exact (f z.1).elim
    exact (f z.1).elim
  have b := generated_bounds hd (X := X) p
  exact full (by omega) b.1 b.2

/-- This rule contains no quantified witnesses from the ambient group. -/
theorem classification (Q : Type v) [Infinite Q] (hd : 2 ≤ d) :
    SumH Q (core d)={X | Law d X} ∧ SumHstar (core d)={X | Law d X} := by
  obtain ⟨u,v⟩ := Strip.criterion Q
    (Strip.modulus_zero (AddMonoidHom.id Int) 1 (by decide)) (finite d) (zero d) (cutoff d)
  have eq : Strip.Rule (core d) (T d+1)={X | Law d X} :=
    Set.ext fun _ => ⟨necessary hd,sufficient hd⟩
  exact ⟨u.trans eq,v.trans eq⟩

#print axioms classification
end AbelianSpectra.Cube
