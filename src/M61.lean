import M60

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem Cloud.parallelogram (H:Cloud X) {n:L4→+ℤ} (h:IsLabel X n P) (hd:Distinct P)
    (ha:n (X a)=0) (he:∀k:Fin 4,k≠3→a≠P k) :
    X (P 0)+X a=X (P 1)+X (P 2) ∨
    X (P 1)+X a=X (P 0)+X (P 2) ∨
    X (P 2)+X a=X (P 0)+X (P 1):=by
  have hp:=H.independent h hd.1 hd.2.1 hd.2.2
  have hh:=indicated n X P (X a)
  simp only [Fin.sum_univ_four,h 0,h 1,h 2,h 3] at hh
  have h₃:num X P (X a) 3=0:=by simpa[ha] using hh
  have e:=expansion X P (X a)
  rw[Fin.sum_univ_four,h₃,zero_smul,add_zero] at e
  have q:=congrFun e 0
  simp only [Pi.add_apply,Pi.smul_apply,H.ht,smul_eq_mul,mul_one] at q
  have t:=H.new_point h hd ha he (i:=0) (by decide)
  have u:=H.new_point h hd ha he (i:=1) (by decide)
  have v:=H.new_point h hd ha he (i:=2) (by decide)
  have aux {x y:L4} (hx:vol X P • x=vol X P • y) : x=y:=by
    ext l;exact mul_left_cancel₀ hp (congrFun hx l)
  by_cases h₀:num X P (X a) 0= -vol X P
  · left
    rw [h₀, u.resolve_right (by omega),v.resolve_right (by omega),neg_smul] at e
    apply aux;rw[smul_add,smul_add,←e];abel
  by_cases h₁:num X P (X a) 1= -vol X P
  · right;left
    rw [t.resolve_right h₀,h₁,v.resolve_right (by omega),neg_smul] at e
    apply aux;rw[smul_add,smul_add,←e];abel
  right;right
  rw [t.resolve_right h₀,u.resolve_right h₁,v.resolve_left (by omega),neg_smul] at e
  apply aux;rw[smul_add,smul_add,←e];abel

end Oda.Concrete.White

