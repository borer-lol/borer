//! Graphs given as edge lists: their strongly connected components and
//! the predecessors of their nodes.

/// Returns the strongly connected component of each node of a graph.
///
/// Tarjan's algorithm on an explicit stack, so a long path costs no native
/// stack. It starts from each node in order, follows each node's edges in
/// order and visits each node and each edge once.
///
/// # Arguments
///
/// * `edges` - The nodes each node has an edge to, by node; every target
///   is below `edges.len()`.
///
/// # Returns
///
/// Per node, its component's number. Two nodes share a number exactly
/// when each reaches the other, and a component reaches only components
/// of lower numbers.
pub(crate) fn components<T: Copy>(edges: &[Vec<T>]) -> Vec<usize>
where
    usize: From<T>,
{
    let n = edges.len();
    let (mut found, mut low): (Vec<Option<usize>>, Vec<usize>) = (vec![None; n], vec![0; n]);
    let (mut component, mut open) = (vec![0usize; n], vec![false; n]);
    let (mut stack, mut walk): (Vec<usize>, Vec<(usize, usize)>) = (Vec::new(), Vec::new());
    let (mut next, mut count) = (0usize, 0usize);
    for root in 0..n {
        if found[root].is_some() {
            continue;
        }
        found[root] = Some(next);
        low[root] = next;
        next += 1;
        stack.push(root);
        open[root] = true;
        walk.push((root, 0));
        while let Some(top) = walk.last_mut() {
            let v = top.0;
            if let Some(&to) = edges[v].get(top.1) {
                let w = usize::from(to);
                top.1 += 1;
                match found[w] {
                    None => {
                        found[w] = Some(next);
                        low[w] = next;
                        next += 1;
                        stack.push(w);
                        open[w] = true;
                        walk.push((w, 0));
                    }
                    Some(at) if open[w] => low[v] = low[v].min(at),
                    Some(_) => {}
                }
                continue;
            }
            walk.pop();
            if let Some(&(u, _)) = walk.last() {
                low[u] = low[u].min(low[v]);
            }
            if found[v] == Some(low[v]) {
                while let Some(w) = stack.pop() {
                    open[w] = false;
                    component[w] = count;
                    if w == v {
                        break;
                    }
                }
                count += 1;
            }
        }
    }
    component
}

/// Returns the predecessors of each block, each once and in index order.
///
/// # Arguments
///
/// * `succs` - Successor block indices, one list per block; an index at
///   or past its length names no block and is left out.
pub(crate) fn predecessors(succs: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); succs.len()];
    for (p, to) in succs.iter().enumerate() {
        for &s in to {
            if let Some(from) = preds.get_mut(s)
                && from.last() != Some(&p)
            {
                from.push(p);
            }
        }
    }
    preds
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::components;

    /// A forward path of a million nodes gives each its own component,
    /// each numbered above the one it reaches, without recursing once per
    /// node.
    #[test]
    fn a_long_path_is_split_without_recursion() {
        const NODES: usize = 1_000_000;
        let edges: Vec<Vec<usize>> = (1..=NODES)
            .map(|next| (next < NODES).then_some(next).into_iter().collect())
            .collect();
        let expected: Vec<usize> = (0..NODES).rev().collect();
        assert_eq!(components(&edges), expected);
    }
}
