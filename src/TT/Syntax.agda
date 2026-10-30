module TT.Syntax where

data Ctx : Set
data Var : (Γ : Ctx) → Set
data Typ : (Γ : Ctx) → Set
data Trm : (Γ : Ctx) → Set

data Ctx where
  ◆ : Ctx
  _,_ : (Γ : Ctx) (A : Typ Γ) → Ctx

infixl 15 _,_

data Var where
  z : {Γ : Ctx} {A : Typ Γ} → Var (Γ , A)
  s : {Γ : Ctx} {A : Typ Γ} (v : Var Γ) → Var (Γ , A)

data Typ where
  Π : {Γ : Ctx} (A : Typ Γ) (F : Typ (Γ , A)) → Typ Γ
  U : {Γ : Ctx} → Typ Γ
  E : {Γ : Ctx} (t : Trm Γ) → Typ Γ

data Trm where
  ` : {Γ : Ctx} (A : Typ Γ) (v : Var Γ) → Trm Γ
  
  ƛ : {Γ : Ctx} (A : Typ Γ) (F : Typ (Γ , A)) (f : Trm (Γ , A)) → Trm Γ
  · : {Γ : Ctx} (A : Typ Γ) (F : Typ (Γ , A)) (f : Trm Γ) (t : Trm Γ) → Trm Γ
