"""Text and page order. Running links lead to the exact Lean modules."""

from layout import (
    TITLE, page, prose as p, theorem, h, eq, caption, figure, table,
    code,
)
import drawings as fig
from references import entry
from measurements import summary

TIMES, RATIO = summary()

AUDIT = "1   /   Audits"
PRICE = "2   /   Cost and disclosure"
FIVE = "3   /   Five authorities"
FORMAT = "4   /   Two views"
NATIVE = "5   /   From program to receipt"
MARK = "6   /   Origins"
LIMIT = "7   /   Scope and evidence"


page("", TITLE, "MarkDouble MarkCharacter MarkPeak TableNecessity",
    figure(181,fig.front),
    p("An auditor may ask whether a row passes a test. Asking costs money and leaves a record. "
      "We give an exact disclosure bound and a compiler for a finite service in which only one "
      "row can fail. Every correct reviewer satisfying two trace laws admits an ordered search "
      "that preserves its privacy guarantees and meets its cost limits."),
    p("A single successful audit that skips a row forces a public distinction. Saving both possible "
      "verdicts privately also forces a hidden distinction. With finite catalogs, independent "
      "pairs and four local edits, one exact filter then characterizes an elementary topos of "
      "two-view records. We trace the compiled search through an ARM64 edit and checked receipts."),
    p("What else can these records establish? For passive marks over any finite order of observers, "
      "we characterize when a ban on increasing counts forces a unique source for every output. "
      "Three marks must differ locally yet agree wherever that view is hidden. Without them, three inputs "
      "can support as many as eight distinguishable outputs."),
    h("The fourth payment"),
    figure(135,fig.fourth,7),
    caption("**Figure 1.** Keep all three inputs and append their majority mark. Break ties with the first. "
            "Every permutation of marks commutes with this rule. A merge exposes it. Going right first gives "
            "A at the last output. Going down first gives B. With just two marks, even every merge misses the extra output."),
)


page(AUDIT,"Which row can the auditor skip?", "ForeignTest ReviewCases ReviewControl",
    p("A service has two possible installations. Both charge the same amount, take the same "
      "number of rounds and interpret every role correctly. One checks where a request is valid. "
      "The other repeats a role check in its place. All domestic requests agree. A particular "
      "foreign request from Cy separates the installations."),
    p("Put Cy in one of two slots. The other contains a domestic request. An issuer who knows "
      "Cy’s position sends a handle before the audit. The reviewer receives only this handle "
      "and the answers to paid questions. Each question names a slot and returns one bit. "
      "Do the four routes there agree with a fresh policy decision?"),
    h("One handle for both positions"),
    figure(114,fig.two,7),
    caption("**Figure 2.** The first probe costs 22 units in addition to three fixed units. "
            "A second probe costs another 22. A failure identifies Cy’s slot. On success the "
            "same two questions and answers occur at either position."),
    p("Suppose a reviewer accepted after reading only slot 0. Move Cy to slot 1 and use the "
      "second installation. Nothing the reviewer saw would change. It would now accept a "
      "wrong installation. The same argument applies if the reviewer starts at slot 1."),
    h("Two handles"),
    p("Let the handle identify Cy’s position. One question now suffices. Saving a read has a "
      "price. The dispatch log can tell the two positions apart even when the verdict is positive. "
      "No compiler operating under the first information rule can buy the saving with faster code."),
    p("We will use this observation twice. It bounds the cost of a correct audit. It also "
      "forces the service’s ledger to contain the distinctions needed for a general construction "
      "of finite records. The second conclusion needs additional assumptions about pure programs."),
    p("Figure 1 asks a different question about the same two views. Given the ability to "
      "change a private mark without changing its report, what can an auditor prove about "
      "the *source* of a payment? Section 6 gives an exact answer."),
)
page(AUDIT,"The information contract", "ForeignTest ReviewLaw ReviewTree ReviewControl ReviewPrice",
    p("Let *I* be a catalog of *n* slots. The hidden input *w* = (*i*, *b*) specifies Cy’s "
      "position *i* and the installation bit *b*. At every other slot put any local history "
      "in which nobody gains a new writer. The route calculation in §3 gives the following "
      "law for a probe at *j*, and the entire audit must return *b*."),
    eq("answer(*w*, *j*) = *b* ∨ (*i* ≠ *j*)"),
    p("The handle *h*(*i*) may identify a slot or a class of slots. Its equality is decidable. "
      "It cannot encode the installation. A desk specifies a relation *D*(*w*, *t*, *y*) on an "
      "input, a finite word of probed slots and a verdict. Repetition and nondeterminism are "
      "allowed. Each input has a complete run. Every such run must be correct."),
    h("Two laws govern what the desk can know"),
    p("**Replay.** If a complete run is possible, it remains possible with the same word "
      "and verdict on any input with the same handle and the same answers along the word."),
    p("**Resumption.** Suppose a run has probe word *u j v*. On any input with that handle "
      "and the same answers on *u*, some complete run starts with *u j*. The answer at *j*, "
      "the remaining word and the verdict may change."),
    p("Causal decision trees obey both laws [1]. Replay alone permits a certificate chosen "
      "in hindsight. On two slots, supply the word 01 for success and just the bad slot for "
      "failure. Every certificate replays. Yet the successful choice of 0 as first probe "
      "cannot be resumed on a failure at 1. This would make two incompatible deadlines look feasible."),
    h("Privacy compares sets of possible records"),
    table(["Reader","Observation"],[
        ("Dispatch","The issued handle alone."),
        ("Reviewer","Handle, ordered probes and answers, tariff and verdict."),
        ("Client","The final audit verdict alone."),
    ],[100,364],pad=3.2),
    p("Two inputs are hidden from a reader if their sets of possible observations coincide. "
      "This is possibilistic privacy [2]. It says nothing about the frequency of an outcome, "
      "physical time or information learned by combining different runs."),
)


page(AUDIT,"A compiler from the lower bound", "ReviewLaw ReviewPrune ReviewReduction ReviewBuckets",
    p("Write *C*(*i*) for the handle class of *i*. Every successful run at *i* must probe every "
      "slot in *C*(*i*). Otherwise put the failing row in an omitted slot of that class. By "
      "replay the same successful run remains possible, contradicting correctness."),
    p("Every refusal at *i* must probe *i*. Otherwise it would replay on success. The reviewer "
      "therefore learns the exact position on refusal. On success all answers agree, and every "
      "run replays at every position with the same handle. The exact test for hiding "
      "(*i*, *b*) and (*j*, *d*) from the reviewer is"),
    eq("*h*(*i*) = *h*(*j*)   ∧   *b* = *d*   ∧   (*b* = true  ∨  *i* = *j*)."),
    theorem("Theorem 1    Ordered search is sufficient",
            "For every correct desk there is a partition with an order inside each block. "
            "Search the issued block until the first failure. This preserves all three readers’ "
            "indistinguishability relations. At each input the new word is a subsequence of "
            "some old word on that input."),
    p("**Construction.** For each occupied handle take one successful word. The finite catalog "
      "allows induction over positions, retaining the first selection for a handle. Erase "
      "probes outside its block and every repeated probe. The lower bound guarantees that "
      "the resulting word lists the block exactly once."),
    p("On success, deletion gives the required subsequence. On failure at *i*, consider the "
      "first occurrence of *i* in the original success word. Every earlier reply still agrees. "
      "Resumption gives a possible old run up to and including that occurrence. Its subsequence "
      "is precisely the new failing word. The handle partition and privacy test are unchanged."),
    p("For example, if the handle means slots 0, 2 or 4, the word 1 2 0 2 3 4 reduces to "
      "2 0 4. A failure at 0 forces a possible old prefix of 1 2 0. The new run needs only 2 0. "
      "No claim that every old log equals a new one is necessary."),
    h("An exact capacity law"),
    p("At most *k* handles and at most *b* probes on every run are feasible exactly when "
      "**n ≤ k b**. Each occupied block needs at most *b* positions. Consecutive blocks attain "
      "the bound. Ten slots need four probes with three handles. If the issuer may send "
      "the verdict, even zero probes suffice. That single change invalidates the bound."),
    p("The selection above is existential for an abstract relation. The executable compiler "
      "on the next page searches finite tables directly. It needs no access to a competing "
      "reviewer’s private strategy."),
)


page(PRICE,"Which promises can coexist?", "ReviewPrice ReviewOrder ReviewFront ReviewCases",
    p("Issuance, checking the handle and returning the verdict cost one unit and one serial "
      "round apiece. A probe costs 20 units and four rounds at the service plus two of each "
      "for transfer and comparison. A slot may add nonnegative fees and delays. For a word *t*,"),
    eq("bill(*t*) = (3, 3) + ∑_{j in t} (22 + fee(*j*), 6 + delay(*j*))."),
    p("A contract gives a cap in each coordinate per input, a grant for each input and probe, "
      "and pairs to keep hidden from each reader. Admission checks every run against all "
      "three requirements. A grant constrains the plan. It supplies no free observation."),
    p("Say *D* is **at least as good as** *E* when *D* hides every pair hidden by *E* for each "
      "reader and for each run of *D* there exists a run of *E* on that input paying at least "
      "as much in both coordinates. This compares simultaneous guarantees, allowing "
      "different nondeterministic choices. Theorem 1 improves or matches every feasible desk."),
    theorem("Theorem 2    Every admitted ordered partition is optimal",
            "Enumerate the partitions, order their blocks internally and reject violations. "
            "The survivors form a complete frontier against all feasible desks. A greatest "
            "desk exists exactly when one distinct table survives."),
    p("**Proof.** Suppose a table improves or matches another. To preserve dispatch privacy "
      "it can only join blocks. On the input where the other table’s first probe fails, "
      "positive work forces the same first probe. Subtract that price and repeat for each "
      "remaining failure. The success bill excludes extra probes. Thus the tables agree. "
      "By Theorem 1 any outside competitor would itself yield such a table."),
    h("A conflict is a positive certificate"),
    table(["Order","Failure at 0","Failure at 1","Success"],[
        ("0 then 1","25 work, 9 rounds","47 work, 15 rounds","47 work, 15 rounds"),
        ("1 then 0","47 work, 15 rounds","25 work, 9 rounds","47 work, 15 rounds"),
    ],[74,129,131,130],pad=3.1),
    p("With zero surcharges, requiring refusal within nine rounds at slot 0 leaves only 01 "
      "when both positions share a handle. Asking "
      "for the same at both slots and keeping positions hidden on success leaves no plan. "
      "With both orders admitted, no single desk matches both. An invitation to choose either "
      "order also gives no budget to execute both."),
)
page(PRICE,"When can the next read go ahead?", "ReviewImage ReviewTicket ReviewPermission ReviewTransfer ReviewRefine",
    p("Let *r* take private inputs to issued handles. For a private test *P*, compute two "
      "public sets. **May** contains a handle if some input behind it passes *P*. "
      "**Must** contains a handle if every such input passes. For any public set *U*,"),
    eq("May(*P*) ⊆ *U*   ↔   *P* ⊆ *r*^{−1}(*U*)        and        *r*^{−1}(*U*) ⊆ *P*   ↔   *U* ⊆ Must(*P*)."),
    p("These are the familiar left and right adjoints to inverse image [4, 5]. For each slot, "
      "May applied to its failure test is precisely the public set that must inspect it on "
      "success. A reachable prefix of positive replies restricts the compatible inputs. "
      "The next probe is authorized exactly when all remaining inputs grant it."),
    p("Take the two-slot case. The grant for slot 1 is absent only on a failure at 0. Asking "
      "1 first is forbidden. A positive reply from 0 rules out that veto. Static unanimity "
      "over the initial inputs would incorrectly rule out both orders."),
    h("A test for reusing an earlier answer"),
    p("Suppose a new report and its private data translate to an old report and its data. "
      "The translations commute with reporting. A new witness always maps to an old witness. "
      "An old positive answer can be reused at a new report exactly when some witness still "
      "exists there. For all tests at once the condition is stronger."),
    theorem("Proposition 3    Lift the entire fiber",
            "Every private row at the translated old report must lift to a private row at "
            "the specified new report. This condition is necessary by singleton tests and "
            "sufficient by transporting a witness. It composes."),
    p("**A counterexample.** One old report contains all four pairs of slot and verdict. A "
      "new report contains just (0, pass) and (1, fail). Its companion contains the other two. "
      "The map on private rows is identity, and both reports map to the old one. Each map "
      "is onto. Each new report still has every slot and every verdict. Yet failure at 0 is "
      "impossible at the first report."),
    p("For handle changes with the private inputs fixed, testing just the *n* failure questions "
      "decides exact reuse for all predicates. If no vacant new report maps to an occupied old "
      "one, this is also equivalent to unchanged optimal success counts at every position."),
    p("The qualification matters. A vacant report can map to a live report without changing "
      "any search length at a real input. An old positive test then has no local witness. "
      "This is one reason to retain public values even when their private rows are absent."),
)


page(PRICE,"The price of hiding the position", "ReviewScale ReviewWords ReviewSearch ReviewWire",
    p("Run *n* isolated positive audits against one indexed store of *n* slots. Each job has "
      "its own hidden input and service. No job sees another’s answers. Allow direct lookup, "
      "zero surcharges and four setup units per slot for the row, endpoint grant, handle "
      "and link. Count setup in both work and serial rounds."),
    table(["Issuer","Work for all jobs","Serial rounds","Position on success"],[
        ("One handle","≥ n(7 + 22n)","≥ n(7 + 6n)","Hidden"),
        ("Slot as handle","29n","13n","Revealed"),
    ],[104,123,111,126]),
    p("The first bounds hold for every allowed reviewer by Theorem 1. The second row is "
      "attained by one probe per job. Both ratios are at least *k* when *n* ≥ 3*k*. This is a "
      "quadratic versus linear separation under different disclosure rules. At 300 slots it "
      "already exceeds a factor of 100 in both logical measures."),
    h("An equally informed interval scan wins on time"),
    p("For the same handle, a conventional scan of the corresponding interval pays exactly "
      "the same logical bill as following the compiled links. We ran both in optimized Rust "
      "on a single Apple M5 Pro. The bit service uses precomputed answers."),
    table(["Handles","Probes","Work","Rounds","Scan, µs","Links, µs"],TIMES,
          [55,83,88,91,74,73],"lrrrrr",10.4,3.4),
    caption("**Table 1.** At 4,096 slots, median of five run medians. Each uses 11 alternating "
            "samples in Rust 1.100.1. Includes construction through receipt production. Batch "
            "verification and all first-failure checks run outside the timed region."),
    p("Across 19 settings in five runs the interval scan won all 95 median comparisons. "
      f"The median ratio of links to scan was {RATIO}. These samples describe one machine."),
    p("Offline enumeration is separate [3]. Lean filled one block at a time. Rust cut "
      "permutations into words. For one through six slots both emitted identical decisions "
      "for 1, 3, 13, 73, 501 and 4,051 plans. Enumeration can take factorial time. The "
      "balanced capacity construction needs no enumeration."),
)
page(FIVE,"Five desks, one clock and stale facts", "FiveDesks MeaningCheck DeskLimits WindowClosure PathCheck",
    p("The example behind the audit has five desks. An identity provider publishes a group "
      "code for absent, reader or writer. A cloud role can lead to a cluster edit. An application "
      "can make a private copy through its own role or through a proxy header. A local exception "
      "in production independently permits a copy. These are four separately checked routes."),
    p("**Reference rule.** Each of the first three routes must open exactly for a current writer "
      "in the home environment with current approval. The fourth needs production and the "
      "exception bit. Each open route has a witness. For a refusal the checker needs a closed "
      "edge on every candidate path. For networks made by series and parallel composition, "
      "the path and cut tests are sound and complete."),
    h("A stale decision can combine facts that never coexisted"),
    p("All desks use one clock. At tick 3 the group and approval can change atomically. A cached "
      "reading of age *d* reflects that change at 3 + *d*. Take a local writer who loses the "
      "role at the instant approval arrives. No tick satisfies the regular rule. At tick 4 all "
      "three uncorrected routes nevertheless open."),
    p("Initially the cloud and application paths check home. The proxy path admits any "
      "member and skips home. The cluster’s approval is one tick old. The application and "
      "header paths use current approval. The group ages are shown below."),
    figure(100,fig.deadlines),
    caption("**Figure 3.** Withdrawal with approval held true and no exception. Solid points "
            "are open ticks. Group ages are two and five on the cloud path, six in the "
            "application and three at the proxy. The first closed tick is excluded."),
    p("For monotone withdrawal with the other tests held open, a route closes at its earliest "
      "dependent expiry. A right closes when the last route closes. Compute those times in "
      "one possible schedule. If two expiries can be (4, 8) or (8, 4), the tight path deadline "
      "is 4 even though each individual maximum is 8. An independent copy grant can outlive both."),
    p("Role translation and consistent authorization have substantial prior work [6, 7]. Here "
      "each edge also has an interpretation test. Calling a reader a writer at the proxy "
      "fails this test even when a later owner always vetoes the access."),
)


page(FIVE,"Which checks are indispensable?", "BeyondMasks RequiredDesks SufficientDesks ControlFront ForeignTest",
    p("A local algorithm sees the tick and its route’s vector of gate replies. It may ignore a "
      "gate or choose among answers. It must always have an answer and all answers must be "
      "correct. It has no prior mutable state or other source of facts. Exclude transitions "
      "into a new writer. These are the only ten additions available."),
    table(["Code","Information or check"],[
        ("Q","Fresh approval at the cluster."),
        ("C, K, A, H","Fresh group at cloud, cluster, application or proxy respectively."),
        ("T, B","Translate only writers, or check the same writer code at the consumer."),
        ("U, V","Enforce home at the proxy or at the header consumer."),
        ("J","A joint authority confirms current writer and home on each regular route."),
    ],[83,381],size=10.6,pad=3.1),
    theorem("Theorem 4    Exact authorization at every tick",
            "A correct local algorithm exists for every route exactly for the installations "
            "satisfying the following formula. For correct interpretation at every edge as well, "
            "add T as a separate conjunct."),
    eq("Q ∧ (J ∨ (A ∧ H ∧ (C ∨ K) ∧ (T ∨ B) ∧ (U ∨ V))).",12.5),
    p("**Necessity.** Equal vectors at the same tick force equal decisions. Approval just "
      "received and approval still pending force Q. Compare a continuing writer with a "
      "withdrawn writer, a reader and a foreign writer. Without the corresponding controls "
      "some route gives identical reports for different required decisions. **Sufficiency.** "
      "Conjoin the actual gate tests. A current writer already held that role "
      "under the restriction above. The fresh controls exclude stale and out-of-scope approvals."),
    p("There are 283 valid installations, with nine incomparable minima. QJ costs 10 work units "
      "in seven rounds. Each local minimum costs 20 in four or five. Requiring interpretation "
      "leaves 146 installations and five minima. No least installation exists."),
    p("The comparison covered 1,024 masks and 1,920 histories each. Lean and a conventional "
      "Rust solver agreed on 9,855,744 bytes. Erasing labels added 1,024 routes in 604 rows "
      "against the original typed policy. Acyclicity alone cannot separate two identical "
      "reports. Conversely, desks on a cycle may each have the same current bit."),
    p("**Back to Cy.** The two audit installations are KQAHTU and KQAHTB. Replacing U by B "
      "repeats the writer check and loses the scope check. Both cost 20 units and four rounds. "
      "Only the foreign test distinguishes them on the audit family."),
)
page(FORMAT,"Programs have two readouts", "ObservationFrame RecordTasks Presenter LocalTables TableOperations",
    p("A **format** consists of finite private rows, finite public reports and a total function "
      "from rows to reports. Equality is decidable in each catalog. A report can have many "
      "rows, one or none. Either catalog may be empty. A pure program gives a total function "
      "at each view. The functions must commute with reporting."),
    figure(112,fig.square),
    caption("**Figure 4.** A public routine must say what it does at a vacant report. "
            "The private table alone cannot determine this answer. Conversely, a public "
            "table can leave the choice between private siblings open."),
    h("Assumptions about the service"),
    p("Call a private row an owner of its report. The implementation names the formats and programs. It has identities and "
      "associative sequencing, a terminal blank and independent pairs with projections and "
      "unique pairing. Thus the pure service already has finite products. Its advertised "
      "menu contains the blank and is closed under componentwise pairing."),
    p("Every advertised format has a name up to reversible translation at both views. Every "
      "name presents an advertised format. Observation preserves identity and composition. "
      "Two programs with the same endpoints are equal exactly when both tables agree. "
      "These are assumptions about pure data. They grant no authority to copy a payment."),
    h("Two different kinds of choice"),
    p("When a client submits a finite table, take the first matching entry. Reject missing "
      "answers and any private answer inconsistent with the public one. Such tables express "
      "precisely the commuting squares. Whether the service can install them on given names "
      "is a separate question."),
    p("We first ask only whether each requested operation is available. For actual code "
      "generation we also require a callable implementation. Existence of programs in a "
      "relation need not give a function selecting them across all interfaces."),
)


page(FORMAT,"Four edits install every compatible table", "TableInput TableCompiler TableUniform TableComposition TableChecks",
    p("Fix the input and output names. Each request below changes one installed routine or "
      "starts one. We never ask to replace an entire table in one operation."),
    table(["Request","Contract"],[
        ("Start","Supply some routine whenever each nonempty input view has a nonempty output view."),
        ("Group","Choose an input owner and a private output. Give that output to all owners of the same report. Update the public answer accordingly."),
        ("Vacant","Change the public answer at one input report with no owner."),
        ("Detail","Change one owner’s answer to another with the same output report."),
    ],[75,389],pad=4.5),
    theorem("Proposition 5    Local editing and full installation",
            "The four requests are available exactly when every compatible table can be "
            "installed on its specified endpoints. The equivalence also holds for callable "
            "implementations and respects identities and sequencing at the readouts."),
    p("**Compiler.** Validate the target tables. Start anywhere. Visit every public input. "
      "If the report has an owner, group its owners using the first owner’s target answer. "
      "Otherwise use a vacant edit. This sets every public result correctly. Refine each "
      "owner’s output by a detail edit. Compatibility ensures each refinement is legal."),
    p("Conversely, every legal edit prescribes a compatible table. If the support condition "
      "holds, finite enumeration supplies a starting table. A uniform installer can therefore "
      "implement every request. The argument uses finite searches and the supplied operations."),
    h("An example with a vacant team"),
    p("Alice and Bo both report team A. Team B has no members. Alice wants blue, Bo green. "
      "Both colors report cool. Team B must report warm. Set A to blue, set B to warm and "
      "refine Bo to green. The compiler also emits a harmless detail edit for Alice."),
    p("There is one start and one edit per catalog entry. This counts instructions. "
      "Finding an owner, constructing the catalog and the implementation cost of a group "
      "edit are separate."),
)


page(FORMAT,"One saved read and one filter", "OneSaving ReviewFragments TableFilter TableNecessity ScopeFundamental",
    p("Suppose a correct review admits *one* successful run shorter than the slot count. "
      "A ledger saves a private value for every position and outcome. At a fixed position "
      "the two outcomes differ. Two saved values have the same public report exactly when "
      "the issued handles agree, including on refusals."),
    p("Fix a positive saved value at any position *i*. After any **installed** pure program "
      "returning a ledger value, ask for a reusable format of matches with this one target. "
      "The inclusion must be installed, injective at both views and exact separately on "
      "private and public rows. A public match may have no matching private owner."),
    theorem("Theorem 6    The structural threshold",
            "Under the assumptions on page 10, the four edits and the recorded saving, the "
            "following conditions are equivalent. The filter exists. The pure service is an "
            "elementary topos. It supports both client tasks on page 14. It is equivalent to "
            "the category of all finite report maps and commuting squares."),
    figure(118,fig.verdicts),
    caption("**Figure 5.** The target is the successful value at *i*. The two values in the left "
            "fiber report the same handle. The successful value at *j* reports a different handle. "
            "These three rows express all possible membership patterns."),
    p("**Why three?** If the handle were constant, every success would need every probe. For "
      "the chosen *i* there is therefore a *j* with a different handle. Recording the verdict "
      "provides the second row over the first handle. A private match always implies a public "
      "match, so the fourth Boolean pattern is impossible."),
    p("At the level of menus, a pilot with a saving, ledger and filter exists exactly for "
      "complete coverage and at least two slots. For a uniform cap *b* smaller than *n*, "
      "with *k* handles, the condition is complete coverage and *n* ≤ *kb*."),
)
page(FORMAT,"Why that single filter is enough", "ReviewMarker ReviewFragments OneFilter TwoViewTheorem MenuClassification",
    h("From the filter to all finite report maps"),
    p("Take any finite format *r* from *X* to *U*, including formats the service has never "
      "named. Encode each private row by equality tests against the catalog *X*. Store each "
      "answer using the two siblings over the first handle in Figure 5. These bits distinguish "
      "private rows and have a constant public report."),
    p("Encode each public report by equality tests against *U*, using the two positive rows "
      "with different reports. On private inputs compute those tests after *r*. Take the "
      "product of all the bits, using the blank for an empty list. The two encodings commute "
      "with reporting and are separately injective. Only the ambient product needs a name."),
    p("Program that product into the ledger. Send a valid private code to the target. Send "
      "any other private code over a valid public code to its sibling. Send codes over invalid "
      "reports to the other handle. The public table simply tests public validity. This square "
      "commutes, so the four edits install it. The one filter recovers precisely the required "
      "format. This includes reports with no private preimage."),
    h("From elementary structure back to the filter"),
    p("There is a subtlety. An equalizer in a restricted menu need not record every public "
      "match. The visible bit embedded in the ledger has a retraction by a report test. "
      "Splitting the resulting idempotent by an equalizer first makes that bit available as "
      "a format, up to a change of names."),
    p("A public-only probe detects public matches. If there were no such probe, a classifier "
      "would force all reports to be reached and their owners unique. Page 15 explains "
      "the obstruction. Our private siblings rule this out. With the probe, matching is exact "
      "at both views, hence supplies the filter. In the other direction full coverage transports "
      "the elementary structure of the finite model."),
    h("What uniqueness means"),
    p("The observation map is full, faithful and essentially surjective. This is the precise "
      "sense of equivalence used here. No global inverse is selected. The universal operations "
      "are unique up to their compatible isomorphisms. Different physical encodings can remain."),
)


page(FORMAT,"Two requests that force the structure", "Relay PolicyDelegation Elementary ViewCodes ProbeDecision AbsentCases",
    p("The following equivalence holds for a category of pure programs with finite products. "
      "It precedes any choice of two views. Read a *test* as membership through a subobject. "
      "Admission of a generalized input means it factors through that inclusion. We assume "
      "neither a complement nor a named truth value."),
    h("Save and resume compatible outputs"),
    p("Let two outputs each have a key in *D*. From any common context a pair with matching "
      "keys can be saved. Every saved value comes from such a pair. Resumption returns both "
      "inputs exactly. No continuation distinguishes two saves of that same pair. Taking the "
      "identity continuation gives uniqueness. These clauses supply the pullback. A pullback "
      "also implements each clause."),
    h("Delegate all future questions"),
    p("For any question format *A* and any supported test on *X* × *A*, issue from *X* a "
      "ticket checked offline against *A*. The check must agree with the original test after "
      "every change of input, including correlated changes of ticket and question. If every "
      "future answer agrees, no continuation may distinguish the issued tickets."),
    p("Raw tickets need not be issued. Reissue the checker’s own predicate. Correctness makes "
      "every answer persist. Privacy makes reissuing twice equal to reissuing once. Split "
      "this idempotent by matching. Its image represents all such tests uniquely, hence "
      "is a power object. Conversely, the unique names in a power object implement issuance."),
    h("The mathematical step"),
    p("Finite limits and power objects give an elementary topos [8, 9]. The power of the "
      "terminal object classifies subobjects. Maps from *A* to the power of *B* are represented "
      "by the power of *A* × *B*. Restrict along the singleton embedding of *B* to obtain "
      "the exponential. Conversely, exponentiating the classifier yields the power objects."),
    p("In our finite model the classifier has exactly the three private values of Figure 5 "
      "over two public values. A private element of an exponential is a commuting square, "
      "reporting its public function. Ordinary finite sets cannot give this semantics. "
      "A public-only point has no global element but has two maps to the visible bit."),
)


page(FORMAT,"Where necessity ends", "TableBarrier TableSeparation FilterLimits FilterAbsence FilterPairing HiddenState",
    p("**The missing probe.** Suppose no format has reports but no owners. At a vacant "
      "report a privately false predicate could then assign any public truth value without "
      "changing which inputs it accepts in full. Uniqueness would collapse all public truth "
      "values. Yet the classifier of a point must distinguish a constant map from one that "
      "differs only by preserving the vacancy. Thus every report has an owner."),
    p("Now a program is determined by its private part. If two owners shared a report, "
      "sending a visible bit to that pair would be monic. Classifying its image would force "
      "a map separating those siblings to factor through the visible bit, violating reporting."),
    h("Delete just one edit"),
    p("Use the same finite formats with extra conditions on their names. Admit exactly the "
      "maps preserving the chosen condition. Products carry it componentwise. These four "
      "examples each retain the other three operations, a fast review and its filter."),
    table(["Omission","Preservation condition on programs"],[
        ("Start","A marked input must map to a marked output."),
        ("Group","Preserve a relation between reports having owners."),
        ("Vacant","Preserve a relation whose distinct pairs are ownerless reports."),
        ("Detail","Preserve a relation between private siblings."),
    ],[80,384],pad=3.4),
    p("For a suitable pair of names the identity on underlying rows is allowed in only one "
      "direction. It is both monic and epic. A subobject classifier would classify this mono "
      "as the whole target, giving the forbidden inverse. The paid capacity law survives "
      "in each example. A general installer on the fixed names cannot."),
    h("Delete a different premise"),
    p("One constant report permits a full scan without a classifier. Forgetting the verdict "
      "allows a one-probe example in ordinary finite sets. Dropping matching can exclude "
      "formats with both vacant and occupied reports. Keeping only reachable public matches "
      "loses a public-only result. Limiting the menu to two public values can retain filters "
      "while losing pairing."),
    p("A hidden register can preserve all displayed tables and spoil exponentials when "
      "readouts cease to determine equality. These are independence results within a "
      "specified interface. Different languages may provide a different basis."),
)
page(NATIVE,"When two programs are the same", "ScopeObserve ScopeSpan ScopeCompose ScopeParallel ScopePortable ScopeLimits",
    p("Choose an admitted ordered partition. Permit one shared edit or one private copy after "
      "a successful review. Each guard is a pair of bits. A zero vetoes the corresponding "
      "route. At use, intersect with a live offer. Prefer sharing, then copying, then refusal. "
      "Normalize by retaining the order table and intersecting all guards once."),
    h("What the observer can ask"),
    p("Fix a batch, prices, terms and slot names. For every hidden input and every live offer, "
      "compare the issued handle, ordered probes and answers, verdict, both charges and route. "
      "These records are available to custody. The clients on page 3 see only their own projections."),
    theorem("Theorem 7    A canonical portable program",
            "For one to 255 slots, two admitted terms agree in all these contexts if and only "
            "if their normalized spans are isomorphic over both endpoints, if and only if "
            "their emitted CA1 programs are byte for byte equal."),
    p("**The span.** The left leg embeds valid requests. In private it pairs a hidden input "
      "with its authentic handle. In public it is identity on the handle catalog. A wrong "
      "handle has no private response. The right leg returns the scheduled word publicly. "
      "It also keeps the actual word, verdict and surviving rights in private."),
    p("**Proof.** On success at each slot the probe sequence recovers that row of the order "
      "table. With any one success, giving only the share bit and then only the copy bit "
      "recovers the two guard bits. These data suffice for every run. An isomorphism over "
      "the left leg fixes inputs and reports. The right leg then identifies the same table "
      "and bits. Decoding the bytes on page 17 recovers them again."),
    h("Composition and its limit"),
    p("Following a span by a pure veto joins the two middle records over their common "
      "interface, the usual pullback of spans [10]. Projection gives an isomorphism to the "
      "fused term. An inverse supplies the uniquely determined intermediate reply. An "
      "isomorphism of each factor also gives one on independent pairs. These constructions "
      "justify substitution through such contexts. Pairing histories spends no edit credit."),
    p("With no slots, all contexts disappear while different guard bytes remain. Testing "
      "only with both rights present hides a latent copy right behind a preferred share. "
      "Full abstraction [11] here is relative to the declared observations and programs."),
)


page(NATIVE,"A review in fourteen bytes", "TableExecution ScopeExtract ScopePortable ScopeIssue ScopeRun",
    p("Take the first order on page 5 with no guard. The two positions have the same handle, "
      "the first element of their common row. A row begins with its length. Bytes and "
      "indices below are decimal. In an offer the share bit precedes the copy bit."),
    figure(83,fig.ca1),
    caption("**Figure 6.** Zero refuses, one shares and two copies. Handle 0 selects row 0. Both rows "
            "appear because the table is indexed by slot."),
    h("Where the bytes come from"),
    p("Install the review’s probe and veto answers using the four edits. At each handle, "
      "follow the routine’s positive continuation to extract the schedule without making "
      "any paid probe. Admission ensures that this yields the bytes of the normal form."),
    p("Before issuance the checker verifies the byte bound, compares the bytes with the "
      "expected program and checks the proposed order under the current terms. It need "
      "not enumerate competitors. A trusted issuer binds the actual input to its handle. "
      "The interpreter needs just a handle, a paid Boolean callback, prices and a live offer."),
    table(["Change at slot 0","Paid exchange","Work","Rounds","Outcome"],[
        ("Both rights","0 yes, 1 yes","47","15","Share"),
        ("Copy only","0 yes, 1 yes","47","15","Copy"),
        ("No route","0 yes, 1 yes","47","15","Refuse"),
        ("Fail at 0","0 no","25","9","Refuse"),
        ("Read grant withdrawn","None","—","—","No issuance"),
        ("Last byte removed","None","—","—","No issuance"),
    ],[143,108,52,65,96],"llrrl",pad=3.25),
    p("Withdrawing a read invalidates the order when a required probe loses permission. "
      "Withdrawing a route can still leave a bill. The worked example in the archive runs "
      "all six cases. In a separate control the indexed plan is valid, yet handing out "
      "handle 1 for a failure at 0 yields a false acceptance."),
    p("CA1 omits identity, policy and current rights. Uniqueness is among emitted programs "
      "with fixed terms. Other interpreters can encode the same computation many ways."),
)
page(NATIVE,"Which prefixes can occur?", "ScopeMandate ScopeRelation ScopeFive ScopeJoint ScopeExact ScopeSystem",
    p("A job adds a separate action row with no new writer, a further restriction, "
      "a storage block and an edit request. An action requires the current owner’s grant, "
      "agreement on the whole calibration batch, permission on that action under the "
      "reference policy, the live restriction and all guards. The action row can be new."),
    p("An experiment gives jobs and proposed records indexed by runs, with any relation on "
      "the runs to be compared. Records may be fictitious. Form the exact image of both "
      "the rows and the related pairs, including both jobs and records in each pair."),
    theorem("Theorem 8    Execution and the five checks",
            "For an admitted order each operational test below is equivalent to its normalized "
            "test on the exact image. In the CA1 range, all five hold exactly when each proposed "
            "record occurs at some stop of its job on the compiled device, for any initial scratch state."),
    table(["Test","Operational question","Normalized check"],[
        ("Authority","Are reads and effects allowed?","Inclusion in grants and mandate"),
        ("Resources","Is each probe paid and debit funded?","Weights and remaining credit"),
        ("Confinement","Are accesses and releases allowed?","Frame and no distinguishing pair"),
        ("Protocol","Are replies and writes in order?","Initial segments of prescribed logs"),
        ("Accountability","Do claim and stamp agree?","Idle, reserved or settled journal"),
    ],[85,190,189],size=10.45,pad=3.6),
    p("**Proof.** Expand the schedule, sum the probe fees, count reservations and split on "
      "the journal state. The protocol fixes the ordered accesses. The price and stamp "
      "then fix the entire record. Page 19 gives the two directions between stops and "
      "legal records. The quantifier over stops is separate for each row."),
    p("For confinement, compare observations at each reader’s logical phase. Preserve the "
      "original payload unless an authorized release says otherwise. Transport a pair as "
      "a pair [13]. With tied dispatch, an erroneous issuer can output 0 for slot 0 and 1 for "
      "slot 1. Comparing each row with itself passes. The cross comparison fails on the "
      "same set of rows. Separate surjections lose the decisive information."),
    p("Here protocol, resources and accountability imply the other two. Dropping one of "
      "these three admits, respectively, a wrong handle, an extra charge or a false stamp. "
      "The five definitions are distinct. The tests have logical dependencies."),
)


page(NATIVE,"The first write spends the credit", "ScopeMask ScopeLower EditCore ScopeCoverage ScopeProgress ScopeResume",
    p("Give the custodian an exclusive loan of fifteen aligned 32-bit words. Six describe "
      "generation, possession, liveness, extent and two rights. Two record claim and seal. "
      "Four store two payloads. Three retain the request. Clear unauthorized route bits on "
      "the loan. The owner’s control words remain unchanged."),
    p("A wrong program or image fails before execution. A changed decision at "
      "dispatch still costs the review but touches no block. Even an arbitrary route "
      "selector on the prepared block can use only a permitted route. An independent "
      "copy grant can survive withdrawal of a group grant."),
    figure(90,fig.cuts,8),
    caption("**Figure 7.** Copy two words and replace the second. Numbers are zero-based instruction "
            "indices in the linked leaf. Open circles on the access line are payload reads. Filled "
            "circles are writes. The three writes after the claim record the request."),
    h("Why the stops agree"),
    p("Lean decodes the 236-byte image and gives a small sequential semantics for the "
      "A64 instructions used [14]. Stop at start, issuance, any paid exchange, any instruction "
      "or return. Project to writes and payload reads in program order. Each instruction "
      "contributes at most one such event. The decoded steps give precisely the specified "
      "access list and the return value."),
    p("Thus each stop yields an initial segment. Conversely, take the first step count "
      "reaching a requested positive segment length. No event can be skipped. The empty "
      "segment and return have explicit stops. Treating each paid exchange as atomic "
      "gives the corresponding argument before the leaf."),
    h("Safety and recovery differ"),
    p("An interrupted edit with a claim cannot debit the retained block again. An unsealed "
      "claim stays private and ties up its credit. On a fresh starting block, recovery "
      "releases only the original payloads or the authorized result with the same charges."),
    p("Five successful reads of claim, seal and request suffice for classification when "
      "the retained region is stable. Four can leave recovery waiting. Mixing snapshots "
      "can give a false identity. No fairness, persistence or eventual settlement follows [15]."),
)


page(NATIVE,"What a receipt establishes", "ScopeSlip ScopeAuthentic CustodyPlayback CustodyControls TableExecution",
    p("Supply a trusted checker with the terms, job, selected proposal, unique serial and "
      "expected checkpoint. Its reference run uses the guarded order and original block. "
      "It neither interprets the submitted CA1 program nor executes the ARM64 leaf."),
    p("A private CR1 receipt carries the serial, program and native image, request, "
      "original block, phase, paid log, accesses, resulting state, charges, debit and "
      "stamp. A checkpoint specifies start, issuance, number of exchanges, number of "
      "accesses in custody or return. Two instructions can have the same checkpoint."),
    p("**Exact reading.** The checker accepts precisely the canonical encoding of an "
      "attainable record there. For fixed external inputs changing any byte fails. Anyone "
      "able to compute the expected record could also submit it without running the leaf. "
      "Actual execution, serial assignment and the reporter’s identity require other evidence."),
    h("A linked run on one Apple Silicon machine"),
    table(["Grid or outcome","Count"],[
        ("Synthetic jobs across three orders and two installations","1,728"),
        ("Successful reviews  /  paid probes","864  /  2,592"),
        ("Refusals  /  shared edits  /  private copies","1,530  /  72  /  126"),
        ("Nonempty access prefixes  /  unsealed claims among them","1,608  /  1,410"),
        ("Checkpoints  /  identical bytes per stream","12,840  /  5,293,380"),
    ],[337,127],"lr",pad=3.8),
    p("The source, Lean lowering, Rust model and linked run agreed byte for byte. At normal "
      "return we checked all words. Thirteen separate entries end just after an access. "
      "Each ran on a fresh copy. Retrying on the state at each nonempty access prefix "
      "refused another edit. The checker rejected all 18 altered receipt cases."),
    p("The native runs test event projections. They do not interrupt a live process. The "
      "checker, forecasts, Rust programs and hardware tests share authorship and operator. "
      "The proof covers the defined transition system, leaving the assembler, linkage, "
      "processor, host isolation and durable storage outside it [12]."),
    h("Where equality begins"),
    p("An arbitrary feasible reviewer yields a frontier order at least as good. From that "
      "order, the compiled tables, portable program, modeled stops and receipt checker "
      "agree exactly. The first step can change the log. The later ones preserve it."),
)
page(MARK,"When counts force a unique origin", "MarkSites MarkUse MarkEnvelope MarkCapacity MarkCharacter",
    p("The compiler acts on records. Can the same interface tell whether an output actually "
      "follows one input? This is a question of provenance [16]. Fix the unmarked step and "
      "outcome. Allow any finite partial order of views. Write *p* ≤ *q* when *q* sees *p*."),
    p("A diagram *X* gives a finite set of positions at each view with restrictions from *q* "
      "to *p* preserving identity and composition. A map commutes with restriction. A marking "
      "is a map *d* from inputs *X* to a diagram of colors *B*. A transfer can be any total "
      "function *F* from markings of *X* to markings of outputs *Y*."),
    p("Fix a list *R* of maps from *B* to itself. A transfer passes if, for every marking "
      "and every recoding *r* in *R*,"),
    eq("*F*(*r* ∘ *d*) = *r* ∘ *F*(*d*)."),
    p("Call a transfer **responsive** if at each view every pair of distinct outputs can be "
      "told apart and every single input can affect some output. For the second test, vary "
      "just that input at this view. Both markings must be compatible. Other views may change."),
    theorem("Theorem 9    From a count to a map",
            "For fixed *B* and *R* the following two conditions are equivalent, quantifying "
            "over every pair of finite input and output diagrams."),
    p("**Count.** Every identity transfer is responsive. No responsive passing transfer "
      "has more outputs than inputs at any view."),
    p("**Origin.** Every passing transfer, including one that fails responsiveness, is "
      "given by one unique map *f* from *Y* to *X*. For every *d*, we have *F*(*d*) = *d* ∘ *f*."),
    h("Put all possible answers in a single ledger"),
    p("At each view collect every function of the input marking returning one color there "
      "and commuting with the tests. Restrict an answer by restricting its value. Evaluation "
      "of the entire ledger passes. Distinct answers differ on some marking, by finite search. "
      "Reads of individual inputs are distinct answers and witness sensitivity by calibration, "
      "the identity clause. Hence ledger evaluation is responsive."),
    p("The count leaves room only for the input reads. Each output of any passing transfer "
      "is in this ledger, so it has a unique origin. Restricting its answer forces the "
      "origins to commute with restriction. Page 22 supplies the converse."),
)


page(MARK,"Why there must be three colors", "MarkThree MarkSource MarkThreshold MarkDouble MarkSafety MarkSuite",
    p("A global color is a compatible choice at every view. A **triple at p** consists of "
      "three global colors, distinct at *p* and equal to one another at every *q* that "
      "cannot see *p*. This includes incomparable views. Use the same definition with "
      "two colors for a pair."),
    theorem("Theorem 10    Exact testability",
            "Some finite list of recodings satisfies Theorem 9 exactly when each view has a "
            "triple. Equivalently, at every view at least one recoding exposes the fourth "
            "payment of Figure 1 on the three compatible branches there."),
    h("Necessity and the converse of Theorem 9"),
    p("Make three input branches distinct wherever *p* is visible and identical elsewhere. "
      "Take their majority at *p* and report it downwards. If a triple is missing, at most "
      "two colors occur together at *p*. Then majority commutes even with irreversible "
      "recodings, since one value occurs at least twice."),
    p("If this answer were a fixed read, make that input the odd one out. Agreement with "
      "majority would force two different reads to coincide on every marking. This contradicts "
      "uniqueness, even when a palette has too few markings to separate the inputs. Thus "
      "origin forces triples. Pairs already make every identity responsive by marking one "
      "input at a time. A passing transfer separating its outputs has distinct origins, "
      "so the count follows."),
    h("Sufficiency and a procedure to find the source"),
    p("Use a triple at *p* to paint arbitrary ternary data there. Higher views consult "
      "the restriction to *p* to select one of the three global colors. Elsewhere all three "
      "coincide. For each local color test equality to it, recoding a hit to red and a "
      "miss to blank by this procedure."),
    p("On ternary inputs an output must select a color present. A test for an absent color "
      "would otherwise turn an all-blank input red. Testing two different absent colors on "
      "a blank input rules this out. Mark a set red and split it into red and blue parts. "
      "If the original set was selected, one part must be selected. Repeating gives a "
      "singleton. Separate it from the rest of its color class and from all other colors. "
      "The singleton wins, so its entire color class must win. Testing equality to each "
      "color extends the result from ternary markings to arbitrary ones."),
    p("This is a finite version of Lawvere’s projection argument [18]. Applying it locally "
      "and testing singletons again forces the chosen positions to restrict together. For "
      "all recodings the resulting property is codensity of the one palette [17]."),
)
page(MARK,"The smallest palette at every view", "MarkLower MarkPalette MarkVacant MarkConservation MarkHistory",
    theorem("Proposition 11    A simultaneous minimum",
            "If *q* sees *k* views including itself, every sufficient palette needs at least "
            "1 + 2*k* colors at *q*. A single palette attains all these bounds at once."),
    figure(119,fig.palette,5),
    caption("**Figure 8.** Arrows forget information. Each row has a blank and a pair of stamps per visible "
            "level. A and B each have five colors but different stamps."),
    p("**Construction.** Give each level a blank and two stamps for every level it sees. "
      "On restriction turn invisible stamps into blanks. Blank and the two stamps of "
      "the current level supply its triple."),
    p("**Lower bound.** Begin with one color at *q*. Visit the levels it sees from less to more "
      "informed. Keep colors separated by their observations so far. The next triple "
      "shares one old observation pattern, matching at most one retained color. At the new "
      "level its three members differ. At least two can join the list."),
    h("Why identity is a real test"),
    p("Inject three private colors into four reports. All responsive transfers passing every "
      "recoding obey the count. Yet two inputs with the same report always get the same "
      "color. Even identity fails separation on those inputs. Growth can be impossible "
      "while origins remain ambiguous."),
    h("Copying, loss and permission"),
    p("For a transfer passing sufficient tests, output separation means injective origins. Input "
      "sensitivity means surjective origins. These are exactly nonincrease and nondecrease "
      "of the total for every nonnegative integer pricing. Pricing one marked input detects either fault."),
    p("With decidable grants, dependence only on permitted inputs is equivalent to permission "
      "for each origin edge. Through responsive, passing and permitted steps the maps compose "
      "backwards. Conservation holds at each prefix, counting held, retired and in-flight positions."),
)


page(MARK,"Three inputs can pay eight outputs", "MarkDouble MarkQuestions MarkAlternatives MarkFan MarkPeak",
    p("The fourth payment is a witness. How large can the excess be? Fix a view *p*. "
      "Allow every finite shape with *n* input positions there and require every recoding, "
      "including irreversible ones. Assume calibration. Count outputs that can be "
      "distinguished pairwise by some compatible markings."),
    theorem("Theorem 12    Exact maximum",
            "At width zero the maximum is zero. With a triple at *p*, the maximum is *n*. "
            "Without a triple, at positive width let *m* = 2^{n−1} − 1. The maximum is "
            "2^{m}. A responsive transfer attains the bound with *n* inputs at every view."),
    table(["Inputs","0","1","2","3","4","5","6"],[
        ("With a triple","0","1","2","3","4","5","6"),
        ("Without","0","1","2","8","128","32,768","2,147,483,648"),
    ],[98,35,35,35,35,45,72,109],"lrrrrrrr",pad=4.6),
    h("Upper bound by binary questions"),
    p("With a triple the local argument of page 22 forces each output at *p* to read an "
      "input there. Otherwise calibration still supplies a pair. This lets us ask arbitrary "
      "binary questions about the colors at *p*. With no input, two constant recodings "
      "would demand different answers to the same question."),
    p("Fix the first input. For each nonempty subset of the remaining positions, mark just "
      "that subset and record one bit of the response. The empty subset must give zero. "
      "For an arbitrary marking ask which positions differ from the first. If the response "
      "bit is zero, the output agrees with the first. Otherwise ask equality to each other "
      "color to recover the output. Agreement on the *m* bits thus determines an answer."),
    h("Why all those bits can vary independently"),
    p("Keep *n* slots everywhere. Restrict by identity, except when leaving the views that "
      "see *p*. Across that boundary send every slot to the first. Each slot at *p* now "
      "traces a global choice agreeing with every other one away from those views. "
      "Three simultaneous colors would give a forbidden triple."),
    p("There are at most two colors at once. Return the first color or the other one as "
      "specified by the bit for the differing subset. Any recoding preserves the subset "
      "or collapses both choices. Every bit table therefore passes. The ledger of page 21 "
      "realizes them together. The one-view count is the familiar count of self-dual "
      "Boolean functions fixing zero [20]."),
)
page(MARK,"Why three laws suffice and two fail", "MarkTwo MarkFive MarkKit MarkMove MarkTie MarkFew",
    p("With two views, a public triple requires three reports that have owners. A private "
      "triple requires three colors sharing a report. The minimum is five private colors "
      "in groups of sizes 3, 1 and 1 over three reports. Write *a*, *b*, *c* over 0, "
      "*d* over 1 and *e* over 2."),
    theorem("Proposition 13    Optimal recodings for this palette",
            "The three laws below suffice on every finite input and output diagram over "
            "these views. No two suffice. Even with all reversible maps, at least two "
            "distinct irreversible ones are necessary."),
    table(["Operation","Images of a b c d e","Images of 0 1 2","Reversible"],[
        ("Spin   S","c a b e d","0 2 1","Yes"),
        ("Exchange   E","d d d a e","1 0 2","No"),
        ("Merge   M","a b a a e","0 0 2","No"),
    ],[126,132,121,85],pad=4.4),
    p("**Upper bound.** Commutation is closed under composition [19]. Read words from left "
      "to right. Set *U* = *M S*^{3} *M* and *V* = *M S*^{3} *E E*. The following words realize all "
      "eight equality tests on page 22. For example, *U* singles out *b*, returning *b* "
      "on a hit and *a* otherwise."),
    table(["Level","Target","Words in the same order"],[
        ("Private","a, b, c, d, e","S²U, U, S⁴U, ES²U, S³ES²U"),
        ("Public","0, 1, 2","ES³V, S³V, V"),
    ],[103,102,259],pad=3.8),
    p("**Lower bound.** If both maps fix 0, a constant public 0 from an empty input passes. "
      "Otherwise one moves 0. This collapses each group of siblings. Let *r* be the other "
      "map. On three siblings *x*, *y*, *z* use this answer."),
    eq("Return *y* if *x* ≠ *z* and *r*(*y*) = *r*(*z*). Otherwise return *x*.",11.9),
    p("It commutes with the collapsing map. For *r*, check equal images directly. Three "
      "different images require a permutation of the large group, which also preserves "
      "the rule. Any proposed fixed input loses when it is the odd one out."),
    p("Every reversible map fixes 0. A single additional map either fixes 0 too or "
      "collapses siblings and so commutes with majority. Each case leaves a false answer. "
      "Three laws mean three identities over all compatible markings, potentially many calls."),
)


page(MARK,"A balanced ledger can switch origins", "MarkSwitch MarkTrial MarkControls MarkInstallation MarkStudy",
    p("Return the inputs unchanged unless all three marks are distinct. In that case "
      "exchange the last two. This transfer is its own inverse. It preserves the full "
      "histogram for every input, passes every permutation and responds to every input. "
      "Yet its second output has no fixed source."),
    figure(104,fig.switch),
    caption("**Figure 9.** Start at the top left. Merge first and the switch has no effect. Switch first "
            "and the merge leaves b in the last place. Any fixed reading of inputs would commute."),
    h("Exhaustive checks on the five-color palette"),
    p("Three siblings admit 29 markings, the 27 triples over 0 and two constant triples. "
      "Lean enumerated equality patterns. Rust separately closed partial assignments under "
      "the 12 permutations. Both found the same 81 single-output rules respecting reports "
      "and permutations. Only the three projections passed the three laws."),
    table(["Further checks in Rust","Result"],[
        ("Ordered triples of those rules","531,441"),
        ("Preserve every histogram","162"),
        ("Of those, vary the permutation with the input","156"),
        ("Pass all three laws and separate the outputs","6"),
        ("Match a fixed permutation directly","6"),
        ("Ordered pairs of recodings defeated","525,625 of 525,625"),
    ],[314,150],"lr",pad=3.3),
    p("The three equal-pair patterns each admit three arrangements of the odd value. "
      "An all-distinct triple admits six. Hence 3³ × 6 = 162. Of the 725² ordered pairs, "
      "455,625 fix report 0 twice. The rule on page 25 defeats the other 70,000."),
    p("The grid and the binary prediction at width three preceded the runs. The larger binary counts "
      "through width five were follow-ups. Four was our initial guess for the maximum "
      "at width three. The proof attempt failed. Eight is sharp. Direct matching with "
      "the same observations tied on fixed origins."),
)
page(MARK,"What the two results share", "TableExecution MarkMenus MarkControls MarkInstallation MarkStudy",
    p("The paid review and the origin test place different demands on a service. The first "
      "needs an audit plan. The second needs repeated marks for a fixed unmarked branch. "
      "Their *pure programs* can come from the same four operations."),
    theorem("Corollary 14    One service can install both",
            "Assume the formats, names and readouts of page 10, callable local edits and a "
            "recorded saving. The filter of Theorem 6 is equivalent to hosting some sufficient "
            "marking test with an exact filter for one member of a private sibling pair. In "
            "either case the service can install the three laws of page 25 and lower an "
            "optimal order for every feasible review in the portable range."),
    p("**Forward.** The ledger filter recovers all formats by Theorem 6. Name the five-color "
      "format. Install the three explicit tables by the same group, vacant and detail edits "
      "used to install audit questions. All three have compatible public actions. Selecting "
      "*b* among *a*, *b*, *c* is an ordinary exact filter in this full service."),
    p("**Back.** Sufficient tests give three occupied public reports. The assumed siblings "
      "and any owner of another report reproduce Figure 5. The selected sibling plays the "
      "role of the positive target. The encoding on page 13 now recovers every format, "
      "including the desired filter on the saved review."),
    h("Two different thresholds"),
    p("In the reverse direction even calibration gives a second occupied report. A pair "
      "can therefore suffice to establish coverage with the sibling filter, while a triple "
      "is essential for the stronger statement that every passing transfer has fixed origins."),
    p("There is also a service whose formats have either no owners at all or an owner for "
      "every report. It runs the fast review and all three recodings. It can filter on *d*, "
      "the only owner of 1, but cannot filter on *b*. Doing so would force it to admit "
      "mixed formats. The choice of target matters."),
    h("What runs together"),
    p("On the 1,728 jobs the installer used 1,728 starts, 18,432 group edits, 9,216 vacant "
      "edits and 55,296 refinements. Five invalid requests failed. On a separate input it "
      "installed all three recodings used to generate the 81 response tables. The storage "
      "leaf does not implement passive marking. No hidden payment is audited by that trial."),
)


page(LIMIT,"Three objections", "ReviewReduction TableSeparation ScopeExact MarkSwitch MarkStudy",
    h("1   ·   Did the assumptions already contain the geometry?"),
    p("Partly. Finite products, complete catalogs, compatible reporting, names for the menu "
      "and equality by both readouts put real structure in the input. With all four edits, "
      "every commuting square on named endpoints is available. The difficult direction is "
      "to obtain *all endpoints*. An exact filter on one reachable target suffices after "
      "a recorded saving. The examples on page 15 retain weaker contracts."),
    p("The alternative client tasks on page 14 are strong as well. Demanding a ticket for "
      "every subobject after arbitrary change of context is close to demanding powers. "
      "The proof derives canonical representatives even with unused tickets. It gives "
      "no reason every authorization service must supply this facility."),
    h("2   ·   What does the mathematics add over ordinary algorithms?"),
    p("One can prove the audit bound by moving a failed slot, solve the finite instances "
      "by search, and check origins directly. The equally informed methods tie on "
      "decisions. The interval scan wins on elapsed time. The count in Theorem 9 quantifies "
      "over all finite transfers. A check of one balanced ledger cannot substitute for it."),
    p("The structural gain is an implication about *all programs* from a small set of "
      "local capabilities, and about *all origins* from a count and calibration. Treating "
      "each view independently loses the requirement that witnesses restrict together. "
      "Relations retaining the entire diagram can express those constraints too. We "
      "establish no separation against all such relational methods."),
    h("3   ·   What was actually executed?"),
    p("Two languages implemented the comparisons. Only the Lean model has the stated "
      "proofs. A linked 59-instruction ARM64 routine ran on synthetic memory under macOS. "
      "Its observations matched the model on the specified grid. This leaves independent "
      "development, scheduling, persistent faults, hostile custody and network transport open."),
    p("For marks we require faithful, passive, repeatable observations of the same branch. "
      "A service that notices instrumentation, hides a ledger or changes branch between "
      "tests is outside the theorem. Equality of marked behavior alone cannot show which "
      "physical token moved. These are models of observations, with explicit limits on who "
      "sees them."),
)


page(LIMIT,"Three tests still open", "OneFilter ReviewFront ReviewRefine ScopeParallel ScopeProgress",
    h("1   ·   Which other interfaces force a topos?"),
    p("Theorem 6 fixes two views, finite data and equality by both tables. Theorem 10 "
      "allows any finite order of views but begins with compatible diagrams already "
      "available. The second theorem does not derive their availability."),
    p("**Test.** Give a service three views, two of which cannot see each other. Permit "
      "only point edits and filters a client can request locally. Require the same "
      "behavior where the views overlap. Find a program that glues locally yet has no "
      "global implementation, or derive a compiler on the fixed names. Does one observed "
      "saving still provide enough bits to recover every format?"),
    h("2   ·   Can the frontier follow a changing grant?"),
    p("Theorem 2 covers every correct desk under the two trace laws, fixed grants, "
      "fixed prices and a single hidden fault. Proposition 3 identifies when a previous "
      "witness can be reused. Neither prices the memory of an old answer across jobs."),
    p("**Test.** Let a second job reuse one signed-off bit. Charge for retaining it and "
      "announce a grant change between the two jobs. Compare allocations with the same "
      "joint disclosures, storage and deadlines on every history. A correct desk that "
      "uses correlation across runs to escape every proposed bound would refute a "
      "straight extension of the ordered frontier."),
    h("3   ·   When can independent implementations substitute?"),
    p("Theorem 7 covers pure guards and pairings. Theorem 8 relates individual stops to "
      "the reference under an exclusive loan. The same programmers and machine tested "
      "both paths. A second operator might bind a different handle, observe a different "
      "clock or lose the debit at restart."),
    p("**Test.** Give two teams just the wire and observation contracts. Change runtimes "
      "after a claim, revoke a route and retry. Require the same paid prefixes and joint "
      "observations, at most one debit and no premature release. Separately test progress "
      "under a declared retention and delivery assumption. A common final answer would "
      "settle none of the intermediate obligations."),
    h("The common limit"),
    p("A saved read must come from a distinction the reviewer may use. A claimed origin "
      "must survive an experiment capable of telling competing origins apart. The results "
      "identify those distinctions for two finite problems."),
)
page(LIMIT,"What we build on", "Elementary ReviewBuckets ScopePortable MarkThreshold MarkPeak",
    h("Information and optimality"),
    p("The move to an indistinguishable input is a decision-tree argument [1]. The handle "
      "acts as advance information, restricted to the slot. Our contribution here is to "
      "reduce a relational, possibly nondeterministic reviewer to an ordered partition "
      "without weakening the three specified privacy relations, then to characterize "
      "every survivor as optimal under one joint order of promises."),
    p("Multi-objective test selection already uses Pareto frontiers [3]. We price the "
      "order and the early exit on each input. Like work on possibilistic security [2], "
      "we distinguish the set of possible observations from their probabilities. The "
      "second trace law is essential to compare costs on refusals."),
    h("Logic and representation"),
    p("Existential and universal quantification along a map are standard adjoints [4, 5]. "
      "The two-view model is a familiar category of finite presheaves [8]. The step from "
      "power objects to elementary structure is classical [9]. The question here is when "
      "a service must support all the formats, and which single selection operation is "
      "enough after observing a saving."),
    p("In one view Lawvere’s result [18] identifies operations commuting with all "
      "recodings with ultrafilters. On a finite set each ultrafilter selects one input. "
      "This is the source of the one-view projection result. Centralizers [19] give "
      "another language for the equations. We ask how count tests, compatible origins "
      "and the failure of local triples interact across a whole order of views."),
    h("Symmetry and conservation"),
    p("For Markov processes, Baez and Fong relate commutation to conservation of expectation "
      "and variance [21]. Petri net place invariants test weighted balances [22]. Renaming "
      "as in nominal sets [23] and restrictions on copying as in linear logic [25] concern "
      "different obligations. An extra majority output respects every renaming. A switch "
      "can preserve every weighted sum of colors while changing the origin."),
    p("Our equations include irreversible maps and quantify over compatible markings. "
      "They test a stronger behavioral contract than a balance. They add no advantage over "
      "a direct check of fixed origins with the same observations. We make no claim of "
      "historical priority for these characterizations."),
)


page(LIMIT,"How to inspect the result", "ScopeFundamental TableExecution MarkStudy",
    p("The archive contains the paper, source, complete finite examples and checkers. Use "
      "the pinned Lean 4.37.1 and Rust 1.100.1 tools. Work in the `one-saved-read` directory "
      "of the research repository. With the tools installed the checks run offline."),
    code(["lean --run Replay.lean --example",
          "lean --run Replay.lean --controls",
          "lean --run Replay.lean --repeat",
          "lean --run tools/Read.lean mark-peak",
          "lean --run tools/Read.lean scope-main --deps"]),
    p("The first command prints the bytes, routes, charges and marking counterexample. "
      "The second challenges the proof audit and its cache. The third compares two fresh "
      "builds including the experiments. Append `--native` to require Apple Silicon macOS. "
      "Other hosts skip the hardware run. Use `--lean` alone for the Lean checks."),
    table(["Claim key","What to look for"],[
        ("review-reduction","Resumption turns a success word into a feasible order."),
        ("review-front","A complete frontier against all correct reviewers."),
        ("edit-threshold","From local edits and a match to elementary structure."),
        ("scope-main","Exactly which implications use the recorded saving."),
        ("edit-optimal","From any feasible desk to a realized frontier order."),
        ("any-tests","From a universal count test to fixed origins."),
        ("mark-peak","The upper bound and an attaining transfer."),
    ],[128,336],pad=3.2),
    p("Read the claim and its paired control, then inspect the cited module. The dependency "
      "listing follows local declarations to the imported library. Transitive axiom checks "
      "continue through the library. All 1,145 indexed theorem statements and 6,452 local "
      "declarations use at most propositional extensionality and quotient soundness. "
      "The proof uses no axiom of choice."),
    p("The fresh Lean kernel replays the modules. Six checker commands [24, 26] read a common "
      "export of the indexed proofs and dependencies, with valid and invalid controls. "
      "Several share code. They share the exporter and this operator. Source hashes bind "
      "the files to the reviewed inventory. No checker can certify that we asked the "
      "right question."),
    caption("The footer links on each page open the corresponding Lean sources. The repository "
            "lists all 107 paired claims, the exact replay boundary and instructions for rebuilding this paper."),
)
SOURCES = "8   /   References"
page(SOURCES, "Information, policy and logic", "",
    caption("Select any title to open the source. The note under each entry gives its role in the argument."),
    *(entry(n) for n in range(1,10)),
)
page(SOURCES, "Programs, observations and origins", "",
    *(entry(n) for n in range(10,19)),
)
page(SOURCES, "Recoding, conservation and proof", "",
    *(entry(n) for n in range(19,27)),
    h("Acknowledgment"),
    p("We thank the developers of Lean and its alternative kernels. The proof archive "
      "includes the exact statements and counterexamples so that a reader can challenge "
      "the modeling choices as well as replay the formal deductions."),
)
