//! Strongly connected components of a graph.

struct TarjanState<'a> {
    edges: &'a [Vec<usize>],
    index: usize,
    indices: Vec<Option<usize>>,
    lowlink: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    sccs: Vec<Vec<usize>>,
}

/// The components with their dependencies first. In a component, the vertex that the search
/// found last comes first, and the vertex where the search entered comes last.
pub fn tarjan_scc(n: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut state = TarjanState {
        edges,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if state.indices[v].is_none() {
            strongconnect(v, &mut state);
        }
    }
    state.sccs
}

fn strongconnect(v: usize, st: &mut TarjanState<'_>) {
    st.indices[v] = Some(st.index);
    st.lowlink[v] = st.index;
    st.index += 1;
    st.stack.push(v);
    st.on_stack[v] = true;

    for &w in &st.edges[v] {
        if st.indices[w].is_none() {
            strongconnect(w, st);
            st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
        } else if st.on_stack[w]
            && let Some(wi) = st.indices[w]
        {
            st.lowlink[v] = st.lowlink[v].min(wi);
        }
    }

    if Some(st.lowlink[v]) == st.indices[v] {
        let mut comp = Vec::new();
        while let Some(w) = st.stack.pop() {
            st.on_stack[w] = false;
            comp.push(w);
            if w == v {
                break;
            }
        }
        st.sccs.push(comp);
    }
}
