//! One variable's webs: which definitions and reads share a value.

use std::collections::BTreeSet;

use super::{EXIT, Edges, Form, Node, Occs};
use crate::sets::Sets;

/// One variable's webs: the web of each definition and read.
///
/// One value finds the webs of every variable of a text in turn
/// ([`Webs::of`]). Each search takes back what the one before it wrote, so
/// it costs the nodes the variable is touched or live at, not the nodes of
/// the graph.
#[derive(Debug)]
pub(super) struct Webs {
    /// The forest: element `n` is the value at node `n`'s entry, `N + n`
    /// node `n`'s definition, `2N` the entry's value and `2N + 1` the
    /// machine's.
    sets: Sets,
    /// The node count `N`.
    n: usize,
    /// Whether a web has a read outside its own compound assignments.
    /// Its root is a live node since [`Sets`] keeps the smallest member.
    read: Vec<bool>,
    /// The reads to mark once every join is made.
    readers: Vec<usize>,
    /// Whether the variable is live where each node starts.
    live: Vec<bool>,
    /// The nodes `live` holds.
    woken: Vec<usize>,
    /// Whether each node writes the variable.
    defs: Vec<bool>,
    /// The nodes `defs` holds.
    written: Vec<usize>,
}

impl Webs {
    /// Returns the webs of no variable yet, over a graph.
    ///
    /// # Arguments
    ///
    /// * `n` - The graph's node count.
    pub(super) fn over(n: usize) -> Self {
        Self {
            sets: Sets::new(2 * n + 2),
            n,
            read: vec![false; n],
            readers: Vec::new(),
            live: vec![false; n],
            woken: Vec::new(),
            defs: vec![false; n],
            written: Vec::new(),
        }
    }

    /// The web of the value read at node `n`.
    ///
    /// # Arguments
    ///
    /// * `n` - The node.
    pub(super) fn read_at(&mut self, n: usize) -> usize {
        self.sets.find(n)
    }

    /// The web of the value node `n` defines.
    ///
    /// # Arguments
    ///
    /// * `n` - The node.
    pub(super) fn def_at(&mut self, n: usize) -> usize {
        self.sets.find(self.n + n)
    }

    /// Tells whether anything reads a definition outside a compound update.
    ///
    /// # Arguments
    ///
    /// * `n` - The defining node.
    pub(super) fn read_def(&mut self, n: usize) -> bool {
        let root = self.def_at(n);
        self.read.get(root) == Some(&true)
    }

    /// Tells whether the variable is live where node `n` starts.
    ///
    /// # Arguments
    ///
    /// * `n` - The node.
    pub(super) fn live_at(&self, n: usize) -> bool {
        self.live.get(n) == Some(&true)
    }

    /// Tells whether a web is the register itself: the entry's value or
    /// one the machine reads or writes.
    ///
    /// # Arguments
    ///
    /// * `root` - The web's root.
    pub(super) fn pinned(&mut self, root: usize) -> bool {
        root == self.sets.find(2 * self.n) || root == self.sets.find(2 * self.n + 1)
    }

    /// Takes back the last variable's webs.
    fn clear(&mut self) {
        self.sets.reset();
        for i in self.woken.drain(..) {
            self.live[i] = false;
            self.read[i] = false;
        }
        for i in self.written.drain(..) {
            self.defs[i] = false;
        }
    }

    /// Finds one variable's webs over the graph, in place of the last one's.
    ///
    /// The value a node reads joins every definition reaching it; a value is
    /// carried across a node that does not define the variable only where the
    /// variable is live, so two definitions join only when some use reads
    /// both.
    ///
    /// # Arguments
    ///
    /// * `v` - The variable.
    /// * `nodes` - The graph's nodes.
    /// * `preds` - Each node's predecessors.
    /// * `occs` - What each node reads and writes.
    /// * `live_out` - The variables the exit reads.
    /// * `touch` - The nodes that read or write the variable.
    pub(super) fn of(
        &mut self,
        v: usize,
        nodes: &[Node],
        preds: &[Edges],
        occs: &[Occs],
        live_out: &BTreeSet<usize>,
        touch: &[usize],
    ) {
        self.clear();
        let n = self.n;
        let (entry, machine) = (2 * n, 2 * n + 1);
        self.sets.union(n, entry);
        for &i in touch.iter().chain(std::iter::once(&EXIT)) {
            let Some(o) = occs.get(i) else {
                continue;
            };
            let handed_back = i == EXIT && live_out.contains(&v);
            let implicit = o.machine.contains(&v);
            let update = o.rmw.iter().any(|(r, _)| *r == v);
            let reads =
                handed_back || implicit || o.reads_all || o.uses.iter().any(|(u, _)| *u == v);
            let writes = update || o.writes_all || o.defs.iter().any(|(d, _)| *d == v);
            if reads {
                self.readers.push(i);
            }
            if (reads || update) && !self.live[i] {
                self.live[i] = true;
                self.woken.push(i);
            }
            if writes && !self.defs[i] {
                self.defs[i] = true;
                self.written.push(i);
            }
            if update {
                self.sets.union(n + i, i);
            }
            if handed_back || implicit || o.pins_all {
                self.sets.union(i, machine);
            }
            if o.writes_all && nodes.get(i).is_some_and(|x| x.form == Form::Machine) {
                self.sets.union(n + i, machine);
            }
        }
        let mut next = 0;
        while let Some(&i) = self.woken.get(next) {
            next += 1;
            for &p in preds.get(i).map_or(&[][..], Edges::as_slice) {
                if !self.live[p] && !self.defs[p] {
                    self.live[p] = true;
                    self.woken.push(p);
                }
                self.sets.union(i, if self.defs[p] { n + p } else { p });
            }
        }
        for i in self.readers.drain(..) {
            self.read[self.sets.find(i)] = true;
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::super::{EXIT, Edges, Form, Node, Occs, Occurrences, Text};
    use super::{Sets, Webs};
    use crate::analysis::decompile::verify::Rng;

    /// What a variable's webs answer: the root of every element, the roots
    /// read, and where the variable is live.
    type Answers = (Vec<usize>, BTreeSet<usize>, Vec<bool>);

    /// Finds a variable's webs with a walk of every node, from the
    /// definition: a node is live when it reads the variable or a live
    /// successor does and the node does not write it.
    ///
    /// # Arguments
    ///
    /// * `v` - The variable.
    /// * `nodes` - The graph's nodes.
    /// * `occs` - What each node reads and writes.
    /// * `live_out` - The variables the exit reads.
    fn plain(v: usize, nodes: &[Node], occs: &[Occs], live_out: &BTreeSet<usize>) -> Answers {
        let n = nodes.len();
        let names = |list: &[(usize, usize)]| list.iter().any(|(x, _)| *x == v);
        let out = |i: usize| i == EXIT && live_out.contains(&v);
        let real: Vec<bool> = occs
            .iter()
            .enumerate()
            .map(|(i, o)| o.reads_all || o.machine.contains(&v) || names(&o.uses) || out(i))
            .collect();
        let defs: Vec<bool> = occs
            .iter()
            .map(|o| o.writes_all || names(&o.defs) || names(&o.rmw))
            .collect();
        let mut live: Vec<bool> = (0..n).map(|i| real[i] || names(&occs[i].rmw)).collect();
        for _ in 0..n {
            for i in 0..n {
                live[i] |= !defs[i] && nodes[i].succ.iter().any(|&s| live[s]);
            }
        }
        let mut sets = Sets::new(2 * n + 2);
        sets.union(n, 2 * n);
        for (i, node) in nodes.iter().enumerate() {
            for &s in node.succ.iter().filter(|&&s| live[s]) {
                sets.union(s, if defs[i] { n + i } else { i });
            }
            if names(&occs[i].rmw) {
                sets.union(n + i, i);
            }
            if occs[i].pins_all || occs[i].machine.contains(&v) || out(i) {
                sets.union(i, 2 * n + 1);
            }
            if occs[i].writes_all && node.form == Form::Machine {
                sets.union(n + i, 2 * n + 1);
            }
        }
        let read = (0..n).filter(|&i| real[i]).map(|i| sets.find(i)).collect();
        let roots = (0..2 * n + 2).map(|x| sets.find(x)).collect();
        (roots, read, live)
    }

    /// Draws a graph and what its nodes do to `vars` variables: loops,
    /// joins, unmodelled instructions and jumps out of the text among them.
    ///
    /// # Arguments
    ///
    /// * `rng` - The generator.
    /// * `vars` - How many variables, not zero.
    fn drawn(rng: &mut Rng, vars: usize) -> (Vec<Node>, Vec<Occs>) {
        let n = 2 + rng.below(12);
        (0..n)
            .map(|i| {
                let form = match (i, rng.below(9)) {
                    (0, _) => Form::Entry,
                    (EXIT, _) => Form::Exit,
                    (_, 0) => Form::Machine,
                    (_, 1) => Form::Leave,
                    _ => Form::Statement,
                };
                let mut succ: Edges = (0..rng.below(3)).map(|_| rng.below(n)).collect();
                succ.sort_unstable();
                succ.dedup();
                let node = Node {
                    line: None,
                    span: (0, 0),
                    form,
                    succ,
                };
                let mut some =
                    || -> Occurrences { (0..rng.below(3)).map(|k| (rng.below(vars), k)).collect() };
                let machine = form == Form::Machine;
                let mut o = Occs {
                    reads_all: machine || form == Form::Leave,
                    writes_all: machine || form == Form::Entry,
                    pins_all: machine,
                    ..Occs::default()
                };
                if form == Form::Statement {
                    (o.defs, o.rmw, o.uses) = (some(), some(), some());
                    o.machine = some().into_iter().map(|(v, _)| v).take(1).collect();
                }
                (node, o)
            })
            .unzip()
    }

    /// The webs found from the nodes a variable is on are those a walk of
    /// every node finds, one [`Webs`] serving every variable of a graph.
    ///
    /// # Panics
    ///
    /// When a root, a read web, a live node or a pin differs.
    #[test]
    fn webs_agree_with_a_walk_of_every_node() {
        const VARS: usize = 4;
        let mut rng = Rng(0x0051_7cc1);
        for _ in 0..3000 {
            let (nodes, occs) = drawn(&mut rng, VARS);
            let n = nodes.len();
            let mut preds = vec![Edges::new(); n];
            for (i, node) in nodes.iter().enumerate() {
                for &s in &node.succ {
                    preds[s].push(i);
                }
            }
            let live_out = BTreeSet::from([rng.below(2 * VARS)]);
            let touch = Text::touching(&occs, VARS);
            let mut webs = Webs::over(n);
            for v in (0..VARS).chain(0..VARS) {
                webs.of(v, &nodes, &preds, &occs, &live_out, &touch[v]);
                let (roots, read, live) = plain(v, &nodes, &occs, &live_out);
                let mut found: Vec<usize> = (0..n).map(|i| webs.read_at(i)).collect();
                found.extend((0..n).map(|i| webs.def_at(i)));
                assert_eq!(found, roots[..2 * n], "variable {v} of {nodes:?} {occs:?}");
                let reads: BTreeSet<_> = (0..n).filter(|&i| webs.read[i]).collect();
                assert_eq!(reads, read, "variable {v} of {nodes:?} {occs:?}");
                let alive: Vec<bool> = (0..n).map(|i| webs.live_at(i)).collect();
                assert_eq!(alive, live, "variable {v} of {nodes:?} {occs:?}");
                for &root in &roots {
                    let pinned = root == roots[2 * n] || root == roots[2 * n + 1];
                    assert_eq!(webs.pinned(root), pinned, "variable {v}");
                }
            }
        }
    }
}
