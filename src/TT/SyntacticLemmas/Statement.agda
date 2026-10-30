module TT.SyntacticLemmas.Statement where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import OpsNotation
open import TT.Syntax
open import TT.Ops
open import TT.HEqLemmas
open import TT.Telescope
open import TT.OpsChain

{- *** -}

data LemmaStage : Set
data IsNxtWkn  : LemmaStage → Set
data IsNxtSub  : LemmaStage → Set
data IsNxtRew  : LemmaStage → Set
data IsWknSub  : LemmaStage → Set
data IsSubWkn  : LemmaStage → Set
data IsSubSub  : LemmaStage → Set
data IsSubRew  : LemmaStage → Set
data IsWknRew  : LemmaStage → Set
data IsRewWkn  : LemmaStage → Set
data IsRewSub  : LemmaStage → Set
data IsRewRew  : LemmaStage → Set
data IsRewId   : LemmaStage → Set
data IsRewComp : LemmaStage → Set

data LemmaStage where
  nxt-wkn  : LemmaStage
  nxt-sub  : (stage : LemmaStage) → IsNxtWkn stage → LemmaStage
  nxt-rew  : (stage : LemmaStage) → IsNxtSub stage → LemmaStage
  wkn-sub  : (stage : LemmaStage) → IsNxtRew stage → LemmaStage
  sub-wkn  : (stage : LemmaStage) → IsWknSub stage → LemmaStage
  sub-sub  : (stage : LemmaStage) → IsSubWkn stage → LemmaStage
  sub-rew  : (stage : LemmaStage) → IsSubSub stage → LemmaStage
  wkn-rew  : (stage : LemmaStage) → IsSubRew stage → LemmaStage
  rew-wkn  : (stage : LemmaStage) → IsWknRew stage → LemmaStage
  rew-sub  : (stage : LemmaStage) → IsRewWkn stage → LemmaStage
  rew-rew  : (stage : LemmaStage) → IsRewSub stage → LemmaStage
  rew-id   : (stage : LemmaStage) → IsRewRew stage → LemmaStage
  rew-comp : (stage : LemmaStage) → IsRewId  stage → LemmaStage

pattern NxtWkn = nxt-wkn

data IsNxtWkn where
  nxt-wkn : IsNxtWkn NxtWkn

pattern NxtSub = nxt-sub NxtWkn nxt-wkn

data IsNxtSub where
  nxt-sub : IsNxtSub NxtSub

pattern NxtRew = nxt-rew NxtSub nxt-sub

data IsNxtRew where
  nxt-rew : IsNxtRew NxtRew

pattern WknSub = wkn-sub NxtRew nxt-rew

data IsWknSub where
  wkn-sub : IsWknSub WknSub

pattern SubWkn = sub-wkn WknSub wkn-sub

data IsSubWkn where
  sub-wkn : IsSubWkn SubWkn

pattern SubSub = sub-sub SubWkn sub-wkn

data IsSubSub where
  sub-sub : IsSubSub SubSub

pattern SubRew = sub-rew SubSub sub-sub

data IsSubRew where
  sub-rew : IsSubRew SubRew

pattern WknRew = wkn-rew SubRew sub-rew

data IsWknRew where
  wkn-rew : IsWknRew WknRew

pattern RewWkn = rew-wkn WknRew wkn-rew

data IsRewWkn where
  rew-wkn : IsRewWkn RewWkn

pattern RewSub = rew-sub RewWkn rew-wkn

data IsRewSub where
  rew-sub : IsRewSub RewSub

pattern RewRew = rew-rew RewSub rew-sub

data IsRewRew where
  rew-rew : IsRewRew RewRew

pattern RewId = rew-id RewRew rew-rew

data IsRewId where
  rew-id : IsRewId RewId

pattern RewComp = rew-comp RewId rew-id

data IsRewComp where
  rew-comp : IsRewComp RewComp

{- *** -}

data LemmaData : (Γ : Ctx) → LemmaStage → Set where
  nxt-wkn  : {Γ : Ctx}
           → (σ : Ops Wkn Γ) (T : Typ Γ)
           → LemmaData Γ NxtWkn
  nxt-sub  : {Γ : Ctx}
           → (σ : Ops Sub Γ) (T : Typ Γ)
           → LemmaData Γ NxtSub
  nxt-rew  : {Γ : Ctx}
           → (σ : Ops Rew Γ) (T : Typ Γ)
           → LemmaData Γ NxtRew
  wkn-sub  : {Γ : Ctx}
           → (T : Typ Γ) (u : Trm Γ)
           → LemmaData Γ WknSub
  sub-wkn  : {Γ : Ctx}
           → (σ : Ops Wkn Γ) (T : Typ Γ) (u : Trm Γ)
           → LemmaData (Γ , T) SubWkn
  sub-sub  : {Γ : Ctx}
           → (σ : Ops Sub Γ) (T : Typ Γ) (u : Trm Γ)
           → LemmaData (Γ , T) SubSub
  sub-rew  : {Γ : Ctx}
           → (σ : Ops Rew Γ) (T : Typ Γ) (u : Trm Γ)
           → LemmaData (Γ , T) SubRew
  wkn-rew  : {Γ : Ctx}
           → (T₁ T₂ : Typ Γ)
           → LemmaData Γ WknRew
  rew-wkn  : {Γ : Ctx}
           → (σ : Ops Wkn Γ) (T₁ T₂ : Typ Γ)
           → LemmaData (Γ , T₁) RewWkn
  rew-sub  : {Γ : Ctx}
           → (σ : Ops Sub Γ) (T₁ T₂ : Typ Γ)
           → LemmaData (Γ , T₁) RewSub
  rew-rew  : {Γ : Ctx}
           → (σ : Ops Rew Γ) (T₁ T₂ : Typ Γ)
           → LemmaData (Γ , T₁) RewRew
  rew-id   : {Γ : Ctx}
           → (T : Typ Γ)
           → LemmaData (Γ , T) RewId
  rew-comp : {Γ : Ctx}
           → (T₁ T₂ T₃ : Typ Γ)
           → LemmaData (Γ , T₁) RewComp

data-lhs : {Γ : Ctx} {stage : LemmaStage} (dta : LemmaData Γ stage) → OpsChain Γ
data-rhs : {Γ : Ctx} {stage : LemmaStage} (dta : LemmaData Γ stage) → OpsChain Γ

data-lhs (nxt-wkn σ T)       = wkn T ⨟ σ , T ⨟ end
data-lhs (nxt-sub σ T)       = wkn T ⨟ σ , T ⨟ end
data-lhs (nxt-rew σ T)       = wkn T ⨟ σ , T ⨟ end
data-lhs (wkn-sub T u)       = wkn T ⨟ sub u ⨟ end
data-lhs (sub-wkn σ T u)     = sub u ⨟ σ ⨟ end
data-lhs (sub-sub σ T u)     = sub u ⨟ σ ⨟ end
data-lhs (sub-rew σ T u)     = sub u ⨟ σ ⨟ end
data-lhs (wkn-rew T₁ T₂)     = wkn T₁ ⨟ rew T₁ T₂ ⨟ end
data-lhs (rew-wkn σ T₁ T₂)   = rew T₁ T₂ ⨟ σ , T₂ ⨟ end
data-lhs (rew-sub σ T₁ T₂)   = rew T₁ T₂ ⨟ σ , T₂ ⨟ end
data-lhs (rew-rew σ T₁ T₂)   = rew T₁ T₂ ⨟ σ , T₂ ⨟ end
data-lhs (rew-id T)          = rew T T ⨟ end
data-lhs (rew-comp T₁ T₂ T₃) = rew T₁ T₂ ⨟ rew T₂ T₃ ⨟ end

data-rhs (nxt-wkn σ T)       = σ ⨟ wkn (T [ σ ]) ⨟ end
data-rhs (nxt-sub σ T)       = σ ⨟ wkn (T [ σ ]) ⨟ end
data-rhs (nxt-rew σ T)       = σ ⨟ wkn (T [ σ ]) ⨟ end
data-rhs (wkn-sub T u)       = end
data-rhs (sub-wkn σ T u)     = σ , T ⨟ sub (u [ σ ]) ⨟ end
data-rhs (sub-sub σ T u)     = σ , T ⨟ sub (u [ σ ]) ⨟ end
data-rhs (sub-rew σ T u)     = σ , T ⨟ sub (u [ σ ]) ⨟ end
data-rhs (wkn-rew T₁ T₂)     = wkn T₂ ⨟ end
data-rhs (rew-wkn σ T₁ T₂)   = σ , T₁ ⨟ rew (T₁ [ σ ]) (T₂ [ σ ]) ⨟ end
data-rhs (rew-sub σ T₁ T₂)   = σ , T₁ ⨟ rew (T₁ [ σ ]) (T₂ [ σ ]) ⨟ end
data-rhs (rew-rew σ T₁ T₂)   = σ , T₁ ⨟ rew (T₁ [ σ ]) (T₂ [ σ ]) ⨟ end
data-rhs (rew-id T)          = end
data-rhs (rew-comp T₁ T₂ T₃) = rew T₁ T₃ ⨟ end
