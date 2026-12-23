// SPDX-License-Identifier: MIT OR Apache-2.0
// X0 owns the aligned record. W1..W4 hold generation, index, word, route.
// The custodian keeps exclusive access until return.
.text
.section __TEXT,__ct_store,regular,pure_instructions
.p2align 2
.globl _catena_commit_image
_catena_commit_image:
.globl _catena_commit
_catena_commit:
    ldr w5, [x0]
    cmp w5, w1
    b.ne Lrefuse
    ldr w5, [x0, #4]
    cmp w5, #1
    b.ne Lrefuse
    ldr w5, [x0, #8]
    cmp w5, #1
    b.ne Lrefuse
    ldr w5, [x0, #24]
    cmp w5, #0
    b.ne Lrefuse
    ldr w5, [x0, #28]
    cmp w5, #0
    b.ne Lrefuse
    ldr w6, [x0, #12]
    cmp w6, #3
    b.hs Lrefuse
    cmp w2, w6
    b.hs Lrefuse

    cmp w4, #1
    b.ne Lprivate
    ldr w5, [x0, #16]
    cmp w5, #1
    b.ne Lrefuse
    b Lclaim
Lprivate:
    cmp w4, #2
    b.ne Lrefuse
    ldr w5, [x0, #20]
    cmp w5, #1
    b.ne Lrefuse

Lclaim:
    str w4, [x0, #24]
    str w1, [x0, #48]
    str w2, [x0, #52]
    str w3, [x0, #56]
    cmp w4, #1
    b.eq Lshared
    ldr w5, [x0, #32]
    str w5, [x0, #40]
    cmp w6, #1
    b.eq Ledit
    ldr w5, [x0, #36]
    str w5, [x0, #44]
Ledit:
    cmp w2, #0
    b.ne LprivateNext
    str w3, [x0, #40]
    b Lfinish
LprivateNext:
    str w3, [x0, #44]
    b Lfinish
Lshared:
    cmp w2, #0
    b.ne LsharedNext
    str w3, [x0, #32]
    b Lfinish
LsharedNext:
    str w3, [x0, #36]
Lfinish:
    str w4, [x0, #28]
    mov w0, w4
    ret
Lrefuse:
    mov w0, wzr
    ret
