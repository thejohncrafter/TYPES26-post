module TT.Ops where

open import Data.Sum using (_⊎_; inj₁; inj₂)
open import OpsNotation
open import TT.Syntax

{- *** -}

data OpKnd : Set
data IsWkn : (knd : OpKnd) → Set

data OpKnd where
  is-wkn : OpKnd
  is-sub : (knd : OpKnd) → IsWkn knd → OpKnd
  is-rew : (knd : OpKnd) → IsWkn knd → OpKnd

data IsWkn where
  is-wkn : IsWkn is-wkn

pattern Wkn = is-wkn
pattern Sub = is-sub is-wkn is-wkn
pattern Rew = is-rew is-wkn is-wkn

{- *** -}

opres : (knd : OpKnd) (Γ : Ctx) → Set
opres Wkn Γ = Var Γ
opres Sub Γ = Var Γ ⊎ Trm Γ
opres Rew Γ = Var Γ

{- *** -}

data Ops : OpKnd → Ctx → Set where
  wkn : {Γ : Ctx} (A : Typ Γ) → Ops Wkn Γ
  sub : {Γ : Ctx} {A : Typ Γ} (t : Trm Γ) → Ops Sub (Γ , A)
  rew : {Γ : Ctx} (A B : Typ Γ) → Ops Rew (Γ , A)
  _,_ : {knd : OpKnd} {Γ : Ctx} (σ : Ops knd Γ) (A : Typ Γ) → Ops knd (Γ , A)

ops-ctx : {knd : OpKnd}
        → (Γ : Ctx)
        → (σ : Ops knd Γ)
        → Ctx
ops-typ : {knd : OpKnd}
        → {Γ : Ctx} (A : Typ Γ)
        → (σ : Ops knd Γ)
        → Typ (ops-ctx Γ σ)
ops-var : {knd : OpKnd}
        → {Γ : Ctx} (v : Var Γ)
        → (σ : Ops knd Γ)
        → opres knd (ops-ctx Γ σ)
ops-trm : {knd : OpKnd}
        → {Γ : Ctx} (t : Trm Γ)
        → (σ : Ops knd Γ)
        → Trm (ops-ctx Γ σ)

ops-var⊎trm : {knd : OpKnd}
            → {Γ : Ctx} (x : Var Γ ⊎ Trm Γ)
            → (σ : Ops knd Γ)
            → Var (ops-ctx Γ σ) ⊎ Trm (ops-ctx Γ σ)

instance
  denote-ops-ctx : {knd : OpKnd} → OpsNotation Ctx (Ops knd) (λ _ _ → Ctx)
  _[_] ⦃ denote-ops-ctx ⦄ = ops-ctx
  denote-ops-typ : {knd : OpKnd} {Γ : Ctx} → OpsNotation (Typ Γ) (λ _ → Ops knd Γ) (λ _ σ → Typ (Γ [ σ ]))
  _[_] ⦃ denote-ops-typ ⦄ = ops-typ
  denote-ops-var : {knd : OpKnd} {Γ : Ctx} → OpsNotation (Var Γ) (λ _ → Ops knd Γ) (λ v σ → opres knd (Γ [ σ ]))
  _[_] ⦃ denote-ops-var ⦄ = ops-var
  denote-ops-trm : {knd : OpKnd} {Γ : Ctx} → OpsNotation (Trm Γ) (λ _ → Ops knd Γ) (λ _ σ → Trm (Γ [ σ ]))
  _[_] ⦃ denote-ops-trm ⦄ = ops-trm

  denote-ops-var⊎trm : {knd : OpKnd} {Γ : Ctx} → OpsNotation (Var Γ ⊎ Trm Γ) (λ _ → Ops knd Γ) (λ _ σ → Var (Γ [ σ ]) ⊎ Trm (Γ [ σ ]))
  _[_] ⦃ denote-ops-var⊎trm ⦄ = ops-var⊎trm

{-# DISPLAY ops-ctx = _[_] #-}
{-# DISPLAY ops-typ = _[_] #-}
{-# DISPLAY ops-var = _[_] #-}
{-# DISPLAY ops-trm = _[_] #-}

{-# DISPLAY ops-var⊎trm = _[_] #-}

ops-ctx Γ       (wkn A)   = Γ , A
ops-ctx (Γ , A) (sub t)   = Γ
ops-ctx (Γ , A) (rew A B) = Γ , B
ops-ctx (Γ , A) (σ , A)   = Γ [ σ ] , A [ σ ]

opres^into : {knd : OpKnd} {Γ : Ctx} (r : opres knd Γ) (A : Typ Γ) → Trm Γ
opres^into {Wkn} v        A = ` A v
opres^into {Sub} (inj₁ v) A = ` A v
opres^into {Sub} (inj₂ t) A = t
opres^into {Rew} v        A = ` A v

opres^zro : {knd : OpKnd} {Γ : Ctx} (A : Typ Γ) → opres knd (Γ , A)
opres^zro {Wkn} A = z
opres^zro {Sub} A = inj₁ z
opres^zro {Rew} A = z

opres^nxt : {knd : OpKnd} {Γ : Ctx} (r : opres knd Γ) (A : Typ Γ) → opres knd (Γ , A)
opres^nxt {Wkn} v        A = s v
opres^nxt {Sub} x        A = x [ wkn A ]
opres^nxt {Rew} v        A = s v

ops-var v     (wkn A)   = s v
ops-var z     (sub t)   = inj₂ t
ops-var (s v) (sub t)   = inj₁ v
ops-var z     (rew A B) = z
ops-var (s v) (rew A B) = s v
ops-var z     (σ , A)   = opres^zro (A [ σ ])
ops-var (s v) (σ , A)   = opres^nxt (v [ σ ]) (A [ σ ])

ops-typ (Π A F) σ = Π (A [ σ ]) (F [ σ , A ])
ops-typ U       σ = U
ops-typ (E t)   σ = E (t [ σ ])

ops-trm (` A v)     σ = opres^into (v [ σ ]) (A [ σ ])
ops-trm (ƛ A F f)   σ = ƛ (A [ σ ]) (F [ σ , A ]) (f [ σ , A ])
ops-trm (· A F f t) σ = · (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (t [ σ ])

ops-var⊎trm {knd} (inj₁ v) σ with knd
... | Wkn = inj₁ (v [ σ ])
... | Sub = v [ σ ]
... | Rew = inj₁ (v [ σ ])
ops-var⊎trm (inj₂ t) σ = inj₂ (t [ σ ])
