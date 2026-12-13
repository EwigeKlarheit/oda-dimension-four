import M3

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

def shade (S:Smooth V I) (j h k:I) (x:L4) :=
  (Walls.mark (S.sl j x),Walls.mark (S.sl h x),Walls.mark (S.sl k x))

theorem Board.middle (M:S.Board v i j h k) (hx:S.sl i x=0) (hy:S.sl i y=0)
    (e:S.shade j h k x=S.shade j h k y) :
    ∃m:L4,S.sl i m=0 ∧ m+m=x+y:=by
  obtain ⟨m,mi,mj,mh,mk⟩:=M.site 0 ((S.sl j x+S.sl j y)/2)
    ((S.sl h x+S.sl h y)/2) ((S.sl k x+S.sl k y)/2)
  refine ⟨m,mi,S.sl_ext v ?_⟩
  have h₁:=Walls.half_mark (s:=S.sl j x) (t:=S.sl j y) (congrArg Prod.fst e)
  have h₂:=Walls.half_mark (s:=S.sl h x) (t:=S.sl h y) (congrArg (fun w=>w.2.1) e)
  have h₃:=Walls.half_mark (s:=S.sl k x) (t:=S.sl k y) (congrArg (fun w=>w.2.2) e)
  intro l hl
  have aux (r:I) (hr:S.sl r m+S.sl r m=S.sl r x+S.sl r y):
      S.sl r (m+m)=S.sl r (x+y):=by unfold sl at *;rw [map_add,map_add];omega
  apply aux
  rcases M.all_rows hl with rfl|rfl|rfl|rfl <;> omega

theorem basis_at (S:Smooth V I) (i:I):∃v:V,∃j h k,S.Board v i j h k:=by
  obtain ⟨v,he⟩:=S.touches i
  exact ⟨v,single_board ((S.level_zero _ _).mpr he)⟩

omit [Fintype I] in
theorem Bars.strict (Y:S.Bars i N T) (F:S.Contact i N T a x) (G:S.Contact i N T b y)
    {m:L4} (hm:S.sl i m=0) (e:m+m=x+y):a=b:=by
  obtain ⟨l,h⟩:=Y m hm
  have he:=congrArg (N l) e
  rw [map_add,map_add] at he
  have h₁:=F.le l
  have h₂:=G.le l
  have eq:l=a:=by by_contra h;have :=F.fit.2 _ h;omega
  have eq':l=b:=by by_contra h;have :=G.fit.2 _ h;omega
  exact eq.symm.trans eq'

end Oda.Concrete.Smooth

