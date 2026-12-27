import StripLists

/-! Minimal representations from both ends of an interval of heights. -/
set_option autoImplicit false
namespace AbelianSpectra.Strip
universe u v
variable {G : Type u} [AddCommGroup G] {C : Set G} {a x y : G}
  {i j k L t q r : Nat} {U V : List G} {H : G →+ Int} {F : Type v} {R : G → F}

structure Band (C : Set G) (a : G) (H : G →+ Int) : Prop where
  left : 0 ∈ C
  right : a ∈ C
  pos : 0 < H a
  low : ∀ c ∈ C, 0 ≤ H c
  high : ∀ c ∈ C, H c ≤ H a

def Residues (a : G) (H : G →+ Int) (R : G → F) :=
  ∀ x y, R x = R y → H y ≤ H x → ∃ n : Nat, x = y + n • a

structure Gap (C : Set G) (a x : G) (L : Nat) : Prop where
  fst : x ∈ Sums C L
  snd : x+a ∈ Sums C L
  miss : ∀ k, k<L → x ∉ Sums C k

theorem Band.nonneg (p : Band C a H) (s : x ∈ Sums C i) : 0 ≤ H x := by
  simpa only [mul_zero] using low_sum p.low s

theorem Gap.top (g : Gap C a x L) (p : Band C a H) : H x < (L:Int)*H a := by
  have e := high_sum p.high g.snd
  rw [map_add] at e
  linarith [p.pos]

theorem Gap.no_top (g : Gap C a x L) (b : a∈C)
    (v : y ∈ Sums C k) (e : x+a=y+q • a) (l : k+q≤L) : q=0 := by
  cases q with
  | zero => rfl
  | succ q =>
    rw [succ_nsmul,←add_assoc] at e
    have r := add_right_cancel e
    exact False.elim (g.miss (k+q) (by omega) (by rw [r]; exact sum_add v (sum_repeat q b)))

structure Opt (C : Set G) (a : G) (H : G →+ Int) (x : G) (L : Nat)
    (U V : List G) (t : Nat) : Prop where
  p : Band C a H
  g : Gap C a x L
  pre : Letters C U
  post : Letters C V
  size : U.length+t=L
  limit : V.length ≤ L
  left : x=U.sum+t • a
  right : x+a=V.sum
  asc : U.Pairwise fun y z => H y ≤ H z
  desc : V.Pairwise fun y z => H z ≤ H y
  best : ∀ k q, k+q ≤ L → ∀ y ∈ Sums C k, x=y+q • a → U.length ≤ k
  least : ∀ k, x+a ∈ Sums C k → V.length ≤ k

theorem choices (p : Band C a H) (g : Gap C a x L) :
    ∃ U V t, Opt C a H x L U V t := by
  classical
  have u : ∃ i, ∃ j : Nat, i+j ≤ L ∧ ∃ y ∈ Sums C i, x=y+j • a :=
    ⟨L,0,le_rfl,x,g.fst,by simp⟩
  obtain ⟨t,l,y,r,e⟩ := Nat.find_spec u
  have v : ∃ i, x+a ∈ Sums C i := ⟨_,g.snd⟩
  obtain ⟨U,L₁,l₁,u₁,a₁⟩ := ordered H r
  obtain ⟨V,L₂,l₂,u₂,a₂⟩ := descending H (Nat.find_spec v)
  refine ⟨U,V,t,p,g,L₁,L₂,?_,?_,by rwa [u₁],u₂.symm,a₁,a₂,?_,?_⟩
  · rw [l₁]
    apply Nat.le_antisymm l
    exact Nat.le_of_not_gt fun z => g.miss _ z (by simpa only [←e] using sum_add r (sum_repeat t p.right))
  · rw [l₂]
    exact Nat.find_min' v g.snd
  · rw [l₁]
    exact fun k q b z m h => Nat.find_min' u ⟨q,b,z,m,h⟩
  · rw [l₂]
    exact fun _ s => Nat.find_min' v s

variable (o : Opt C a H x L U V t)

include o

theorem Opt.pre_in (l : i≤U.length) : part U i ∈ Sums C i := part_in o.pre l
theorem Opt.post_in (l : i≤V.length) : part V i ∈ Sums C i := part_in o.post l

theorem Opt.eq_left : H x = H U.sum + (t:Int)*H a := by
  rw [o.left,map_add,map_nsmul,nsmul_eq_mul]

theorem Opt.eq_right : H V.sum = H x + H a := by rw [←o.right,map_add]

theorem Opt.bot : (t:Int)*H a ≤ H x := by
  rw [o.eq_left]
  have b := o.p.nonneg (x:=U.sum) (i:=U.length) ⟨U,rfl,o.pre,rfl⟩
  exact le_add_of_nonneg_left b

theorem Opt.sizes : 1≤U.length ∧ t+1 ≤ V.length := by
  have e := high_sum o.p.high (x:=V.sum) (h:=V.length) ⟨V,rfl,o.post,rfl⟩
  rw [o.eq_right] at e
  have b : ((t:Int)+1)*H a ≤ (V.length:Int)*H a := by linarith [o.bot]
  have s := Int.le_of_mul_le_mul_right b o.p.pos
  have := o.limit
  have := o.size
  omega

theorem Opt.pre_slope (l : i≤U.length) :
    (L:Int)*H (part U i) ≤ (i:Int)*H x := by
  have a := initial_le l o.asc
  have b := Int.mul_le_mul_of_nonneg_left (high_sum o.p.high (o.pre_in l))
    (Int.natCast_nonneg t)
  rw [o.eq_left,←o.size,Nat.cast_add]
  linarith

theorem Opt.post_slope (l : i≤V.length) :
    (i:Int)*(H x+H a) ≤ (L:Int)*H (part V i) := by
  rw [←o.eq_right]
  exact (initial_ge l o.desc).trans (Int.mul_le_mul_of_nonneg_right
    (by have := o.limit; omega) (o.p.nonneg (o.post_in l)))

theorem Opt.pre_strict (l : i≤U.length) (n : 0<i) : H (part U i) < (i:Int)*H a := by
  have b := o.pre_slope l
  have s := Int.mul_lt_mul_of_pos_left (o.g.top o.p) (show (0:Int)<i by omega)
  by_contra bad
  have v := Int.mul_le_mul_of_nonneg_left (le_of_not_gt bad) (Int.natCast_nonneg L)
  linarith

theorem Opt.post_pos (l : i≤V.length) (n : 0<i) : 0 < H (part V i) := by
  have b := o.post_slope l
  have s := Int.mul_pos (show (0:Int)<i by omega)
    (show 0<H x+H a by have := o.p.nonneg o.g.fst; have := o.p.pos; omega)
  by_contra bad
  have v := Int.mul_le_mul_of_nonneg_left (le_of_not_gt bad) (Int.natCast_nonneg L)
  linarith

/-- A prefix on the left cannot be replaced using fewer nonterminal letters. -/
theorem Opt.pre_replace (l : i ≤ U.length) (s : y ∈ Sums C k)
    (e : part U i = y + q • a) (w : k+q≤i) : i ≤ k := by
  have m := sum_add s (rest_in o.pre i)
  have b := o.best (k+(U.length-i)) (q+t) (by have := o.size; omega) _ m (by
    rw [o.left,←part_add U i,e,add_nsmul]
    ac_rfl)
  omega

/-- All copies of the top endpoint on the left may be used in a replacement. -/
theorem Opt.pre_exchange (l : i ≤ U.length) (s : y ∈ Sums C k)
    (e : y=part U i + q • a) (w : q ≤ t) : i+q ≤ k := by
  by_contra bad
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le w
  have r := sum_add (sum_add s (rest_in o.pre i)) (sum_repeat b o.p.right)
  refine o.g.miss (k+(U.length-i)+b) (by have := o.size; omega) ?_
  rw [o.left,←part_add U i,add_nsmul]
  rw [e] at r
  convert r using 1
  ac_rfl

/-- A prefix on the right cannot be replaced by a shorter word, or by a
word containing the top endpoint and fitting the available slots. -/
theorem Opt.post_replace (l : i ≤ V.length) (s : y ∈ Sums C k)
    (e : part V i = y + q • a) (w : k+q+(V.length-i)≤L) : q=0 ∧ i ≤ k := by
  have b := sum_add s (rest_in o.post i)
  have a₁ : x+a = y+(V.drop i).sum+q • a := by
    rw [o.right,←part_add V i,e]
    ac_rfl
  have eq := o.g.no_top o.p.right b a₁ (by omega)
  rw [eq,zero_nsmul,add_zero] at a₁
  have r := o.least _ (by rw [a₁]; exact b)
  exact ⟨eq,by omega⟩

end AbelianSpectra.Strip
